module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_reverse_family_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_inv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_tangent_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2b1 (`S_h_4b2b1_norm_gen_uniform_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 0: Convenience Accessors for `T_h_4b2a` -/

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


/-! ### Section 2: Contact Isotopy, Weighted Path Analyticity, and Tube Flow -/

private lemma h2_analyticAt_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a := by
  have heq : (fun x => (f x, g x)) =
      (⇑(ContinuousLinearMap.inl ℂ F G) ∘ f) + (⇑(ContinuousLinearMap.inr ℂ F G) ∘ g) := by
    funext x; apply Prod.ext <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt (f a)).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt (g a)).comp hg)

private lemma h2_ana_snd_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (x : E × F × G) : AnalyticAt ℂ (fun w : E × F × G => w.2.1) x :=
  ((ContinuousLinearMap.fst ℂ F G).comp (ContinuousLinearMap.snd ℂ E (F × G))).analyticAt x

private lemma h2_ana_snd_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (x : E × F × G) : AnalyticAt ℂ (fun w : E × F × G => w.2.2) x :=
  ((ContinuousLinearMap.snd ℂ F G).comp (ContinuousLinearMap.snd ℂ E (F × G))).analyticAt x

private lemma h2_analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Fin 2 → ℂ} {a : E}
    (h0 : AnalyticAt ℂ (fun x => f x 0) a) (h1 : AnalyticAt ℂ (fun x => f x 1) a) :
    AnalyticAt ℂ f a := by
  have heq : f = fun x => (f x 0) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      (f x 1) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)


private lemma h2_analyticAt_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (a : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) a)
  | insert b t hb ih =>
    have heq : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))


private def h2SegIntCLM (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    C(AnalyticRadialLift.Segment, F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ t in (0 : ℝ)..1, h (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      map_add' := fun h1 h2 => by
        have hc1 : Continuous (fun t : ℝ => h1 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h1.continuous.comp continuous_projIcc
        have hc2 : Continuous (fun t : ℝ => h2 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h2.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
      map_smul' := fun c h => by
        exact intervalIntegral.integral_smul c (fun t : ℝ => h (Set.projIcc (0 : ℝ) 1 zero_le_one t)) }
    1
    (fun h => by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖h (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖ ≤ ‖h‖ :=
        fun t _ => ContinuousMap.norm_coe_le_norm h _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      simpa using h1)

private lemma h2_analytic_div_s_gen {X F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Srad : ℝ} {W : Set X} (hS : 0 < Srad) (hOW : IsOpen W)
    {f : ℂ × X → F} (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) Srad ×ˢ W))
    (hf0 : ∀ x ∈ W, f (0, x) = 0) :
    let Om : Set (ℂ × X) := Metric.ball (0 : ℂ) Srad ×ˢ W
    ∃ g : ℂ × X → F,
      AnalyticOnNhd ℂ g Om ∧
      (∀ p ∈ Om, f p = p.1 • g p) ∧
      (∀ x ∈ W, g (0, x) = fderiv ℂ f (0, x) (1, 0)) := by
  dsimp only
  set Om : Set (ℂ × X) := Metric.ball (0 : ℂ) Srad ×ˢ W
  set g : ℂ × X → F := fun p => ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)
  have hmem_seg : ∀ (p : ℂ × X), p ∈ Om → ∀ t ∈ Set.Icc (0 : ℝ) 1, (((t : ℝ) : ℂ) * p.1, p.2) ∈ Om := by
    intro p hp t ht
    refine ⟨?_, hp.2⟩
    simp only [Om, Set.mem_prod, Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg p.1) ht.2).trans_lt hp.1
  have hD1_ana : AnalyticOnNhd ℂ (fun p : ℂ × X => fderiv ℂ f p (1, 0)) Om := by
    intro p hp; obtain ⟨ser, ρ, hser⟩ := hf p hp
    exact ((ContinuousLinearMap.apply ℂ F ((1 : ℂ), (0 : X))).comp_hasFPowerSeriesOnBall hser.fderiv).analyticAt
  have hmul : ∀ p ∈ Om, f p = p.1 • g p := by
    intro p hp
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)) (Set.Icc (0 : ℝ) 1) :=
      hD1_ana.continuousOn.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
        fun t ht => hmem_seg p hp t ht
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => f (((u : ℝ) : ℂ) * p.1, p.2))
          (p.1 • fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)) t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      have hfd := (hf _ (hmem_seg p hp t ht')).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun u : ℝ => (((u : ℝ) : ℂ) * p.1, p.2)) (p.1, 0) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const p.1).congr_deriv (one_mul p.1)).prodMk (hasDerivAt_const t p.2)
      refine ((hfd.restrictScalars ℝ).comp_hasDerivAt t hline).congr_deriv ?_
      change fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (p.1, 0) = _
      rw [show (p.1, (0 : X)) = p.1 • ((1 : ℂ), (0 : X)) from Prod.ext (by simp) (by simp), map_smul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcont.intervalIntegrable_of_Icc zero_le_one).smul p.1)
    rw [intervalIntegral.integral_smul] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0 p.2 hp.2, sub_zero] at hftc
    exact hftc.symm
  have hg0 : ∀ x ∈ W, g (0, x) = fderiv ℂ f (0, x) (1, 0) := fun x _ => by
    simp only [g, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨g, ?_, hmul, hg0⟩
  intro p hp
  by_cases hs : p.1 ≠ 0
  · have hEq : g =ᶠ[𝓝 p] fun q : ℂ × X => q.1⁻¹ • f q := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Om ∩ {q | q.1 ≠ 0}, ((Metric.isOpen_ball.prod hOW).inter (isOpen_ne.preimage continuous_fst)).mem_nhds ⟨hp, hs⟩,
        fun q hq => by dsimp only; rw [hmul q hq.1, inv_smul_smul₀ hq.2]⟩
    exact ((analyticAt_fst.inv hs).smul (hf p hp)).congr hEq.symm
  · have hp_eq : p = (0, p.2) := Prod.ext (not_ne_iff.mp hs) rfl
    rw [hp_eq]
    let swapL : X × ℂ →L[ℂ] ℂ × X := (ContinuousLinearMap.snd ℂ X ℂ).prod (ContinuousLinearMap.fst ℂ X ℂ)
    let swapR : ℂ × X →L[ℂ] X × ℂ := (ContinuousLinearMap.snd ℂ ℂ X).prod (ContinuousLinearMap.fst ℂ ℂ X)
    let A : X × ℂ → F := fun y => fderiv ℂ f (y.2, y.1) (1, 0)
    have hA_ana : AnalyticAt ℂ A (p.2, 0) :=
      AnalyticAt.comp (g := fun q : ℂ × X => fderiv ℂ f q (1, 0)) (f := swapL) (hD1_ana (0, p.2) ⟨by simp [hS], hp.2⟩) (swapL.analyticAt (p.2, 0))
    obtain ⟨radial, hrad_ana, hrad_eq⟩ := AnalyticRadialLift.exists_radial_lift A p.2 hA_ana
    have hcomp_ana : AnalyticAt ℂ (fun q : ℂ × X => h2SegIntCLM F (radial (swapR q))) (0, p.2) :=
      ((h2SegIntCLM F).analyticAt _).comp (AnalyticAt.comp (g := radial) (f := swapR) hrad_ana (swapR.analyticAt (0, p.2)))
    have hEq : g =ᶠ[𝓝 ((0 : ℂ), p.2)] fun q : ℂ × X => h2SegIntCLM F (radial (swapR q)) := by
      filter_upwards [(swapR.continuous.continuousAt (x := ((0 : ℂ), p.2))).eventually hrad_eq] with q hq
      change ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * q.1, q.2) (1, 0) =
        ∫ t in (0 : ℝ)..1, radial (swapR q) (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      rw [hq (Set.projIcc (0 : ℝ) 1 zero_le_one t)]; simp [A, swapR, Set.projIcc_of_mem zero_le_one ht']
    exact hcomp_ana.congr hEq.symm



private lemma h2_weightDil_ana (s : ℂ) (x : H2ContactPt) :
    AnalyticAt ℂ (fun p : ℂ × H2ContactPt => h2WeightDil p.1 p.2) (s, x) := by
  have h1 : AnalyticAt ℂ (fun p : ℂ × H2ContactPt => p.1 ^ 2 * p.2.1) (s, x) :=
    (analyticAt_fst.pow 2).mul (analyticAt_fst.comp analyticAt_snd)
  have h2 : AnalyticAt ℂ (fun p : ℂ × H2ContactPt => p.1 • p.2.2) (s, x) :=
    analyticAt_fst.smul (analyticAt_snd.comp analyticAt_snd)
  exact h2_analyticAt_prod h1 h2

private lemma h2_weightDil_norm_le (s : ℂ) (x : H2ContactPt) :
    ‖h2WeightDil s x‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
  have h1 : ‖s ^ 2 * x.1‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (le_max_left _ _) (norm_fst_le x) (norm_nonneg _)
      (le_trans (pow_nonneg (norm_nonneg s) 2) (le_max_left _ _))
  have h2 : ‖((fun i => s * x.2.1 i), (fun i => s * x.2.2 i))‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
    have hsm : ((fun i => s * x.2.1 i), (fun i => s * x.2.2 i)) = s • x.2 := rfl
    rw [hsm, norm_smul]
    exact mul_le_mul (le_max_right _ _) (norm_snd_le x) (norm_nonneg _)
      (le_trans (norm_nonneg s) (le_max_right _ _))
  exact max_le h1 h2


private lemma h2_fderiv_F1PhasePt_expand (f : F1PhasePt → ℂ) (q v : F1PhasePt) :
    fderiv ℂ f q v =
      ∑ i : Fin 3, (v.1 i * f1DY i f q + v.2 i * f1DP i f q) := by
  have hv : v = ∑ i : Fin 3,
      (v.1 i • (Pi.single i (1 : ℂ), (0 : F1Coord)) +
       v.2 i • ((0 : F1Coord), Pi.single i (1 : ℂ))) := by
    apply Prod.ext <;> (funext j; fin_cases j <;> simp [Fin.sum_univ_three])
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl


private lemma h2_hasDerivAt_mk_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) (x : E) : HasDerivAt (fun u : ℂ => (u, x)) ((1 : ℂ), (0 : E)) a :=
  (hasDerivAt_id a).prodMk (hasDerivAt_const a x)

private lemma h2_hasDerivAt_mk_left_comp {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : ℂ × E → G} {a : ℂ} {x : E} (hf : DifferentiableAt ℂ f (a, x)) :
    HasDerivAt (fun τ : ℂ => f (τ, x)) (fderiv ℂ f (a, x) (1, 0)) a :=
  hf.hasFDerivAt.comp_hasDerivAt a (h2_hasDerivAt_mk_left a x)

private lemma h2_hasFDerivAt_mk_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E) (x : F) :
    HasFDerivAt (fun y : F => (a, y)) (ContinuousLinearMap.inr ℂ E F) x :=
  (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)

private lemma h2_fderiv_mk_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {x : F} (hf : DifferentiableAt ℂ f (a, x)) (v : F) :
    fderiv ℂ (fun y : F => f (a, y)) x v = fderiv ℂ f (a, x) (0, v) := by
  have hfd : HasFDerivAt (fun y : F => f (a, y))
      ((fderiv ℂ f (a, x)).comp (ContinuousLinearMap.inr ℂ E F)) x :=
    hf.hasFDerivAt.comp x (h2_hasFDerivAt_mk_right a x)
  rw [hfd.fderiv]; rfl


private lemma h2_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : F1Coord)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : F1Coord)) =
      fun x => f0 x • Pi.single 0 (1 : ℂ) + f1 x • Pi.single 1 (1 : ℂ) + f2 x • Pi.single 2 (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma h2_contactPt_coords_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → H2ContactPt} {a : E} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => (f x).1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 0) a ∧ AnalyticAt ℂ (fun x => (f x).2.1 1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 0) a ∧ AnalyticAt ℂ (fun x => (f x).2.2 1) a :=
  ⟨((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf⟩

private lemma h2_weightedLeading_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} {L : E → Matrix (Fin 4) (Fin 4) ℂ} {g : E → H2ContactPt} {a : E}
    (hlam : AnalyticAt ℂ lam a) (hL : ∀ i j : Fin 4, AnalyticAt ℂ (fun x => L x i j) a)
    (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => h2WeightedLeading (lam x) (L x) (g x)) a := by
  obtain ⟨hz, hq0, hq1, hp0, hp1⟩ := h2_contactPt_coords_ana hg
  have hu : ∀ j : Fin 4, AnalyticAt ℂ (fun x => h2ToSymp (g x).2 j) a := fun j => by
    fin_cases j; exacts [hq0, hq1, hp0, hp1]
  have hmul : ∀ i : Fin 4, AnalyticAt ℂ (fun x => (L x).mulVec (h2ToSymp (g x).2) i) a := fun i => by
    rw [show (fun x => (L x).mulVec (h2ToSymp (g x).2) i) = fun x => ∑ j : Fin 4, L x i j * h2ToSymp (g x).2 j from
      funext fun x => by simp [Matrix.mulVec, dotProduct]]
    exact h2_analyticAt_sum _ _ _ fun j _ => (hL i j).mul (hu j)
  have hQ : AnalyticAt ℂ (fun x => h2LeadingQuad (lam x) (L x) (h2ToSymp (g x).2)) a :=
    (analyticAt_const (v := (1 / 2 : ℂ))).mul ((hlam.mul (((hu 2).mul (hu 0)).add ((hu 3).mul (hu 1)))).sub
      (((hmul 2).mul (hmul 0)).add ((hmul 3).mul (hmul 1))))
  exact h2_analyticAt_prod ((hlam.mul hz).add hQ)
    (h2_analyticAt_prod (h2_analyticAt_fin2 (hmul 0) (hmul 1)) (h2_analyticAt_fin2 (hmul 2) (hmul 3)))

private lemma h2_contactTransPhase_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → H2ContactPt} {q : E → F1PhasePt} {a : E}
    (hb : AnalyticAt ℂ b a) (hq : AnalyticAt ℂ q a) :
    AnalyticAt ℂ (fun x => h2ContactTransPhase (b x) (q x)) a := by
  obtain ⟨b1, bq0, bq1, bp0, bp1⟩ := h2_contactPt_coords_ana hb
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).1 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hq
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).2 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hq
  exact h2_analyticAt_prod
    (h2_analyticAt_fin3 (((hy 0).add b1).sub ((bp0.mul (hy 1)).add (bp1.mul (hy 2))))
      ((hy 1).add bq0) ((hy 2).add bq1))
    (h2_analyticAt_fin3 (hp 0) ((hp 1).add (bp0.mul (hp 0))) ((hp 2).add (bp1.mul (hp 0))))

private lemma h2_p9ToH2Pt_h2ToP9Pt (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h2_h2ToP9Pt_p9ToH2Pt (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i; fin_cases i <;> rfl

private lemma h2_phaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h2_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma h2_phaseToContact_scale (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h2_pi_ana {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ (fun w : F1PhasePt => p9ToH2Pt (f1PhaseToContact w)) q := by
  have h0 : q.2 0 ≠ 0 := hq
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact h2_analyticAt_prod (hy 0)
    (h2_analyticAt_prod (h2_analyticAt_fin2 (hy 1) (hy 2))
      (h2_analyticAt_fin2 ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)))

private lemma h2_conicTube_basics (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) ∧ f1IsConic (h2ConicTube a0 r) ∧ h2ConicTube a0 r ⊆ f1ConicSector := by
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine ⟨?_, ?_, fun q hq => hq.1⟩
  · rw [Metric.isOpen_iff]; intro q hq
    have hcont : ContinuousAt (fun w : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact w) - a0‖) q :=
      ((h2_pi_ana hq.1).continuousAt.sub continuousAt_const).norm
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (hOsec.mem_nhds hq.1)
      (hcont.preimage_mem_nhds ((isOpen_gt' r).mem_nhds hq.2)))
  · intro q hq c hc
    exact ⟨mul_ne_zero hc hq.1, by
      show ‖p9ToH2Pt (f1PhaseToContact (q.1, c • q.2)) - a0‖ < r
      rw [h2_phaseToContact_scale q hc]; exact hq.2⟩

private lemma h2_contactSymplect_pi (φ : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    let Φq := f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    Φq ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact Φq) = φ (p9ToH2Pt (f1PhaseToContact q)) ∧
    Φq.2 0 = (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 := by
  dsimp only
  have ht : (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact ⟨ht, by simp only [f1ContactSymplect, h2_phaseToContact_contactToPhase _ ht, h2_p9ToH2Pt_h2ToP9Pt],
    by simp [f1ContactSymplect, f1ContactToPhase]⟩

private lemma h2_contactSymplect_comp
    (φ1 φ2 : H2ContactPt → H2ContactPt) (c1 c2 : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc2 : c2 (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (p9ToH2Pt y))) (fun y => c1 (p9ToH2Pt y))
      (f1ContactSymplect (fun y => h2ToP9Pt (φ2 (p9ToH2Pt y))) (fun y => c2 (p9ToH2Pt y)) q) =
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (φ2 (p9ToH2Pt y))))
      (fun y => c1 (φ2 (p9ToH2Pt y)) * c2 (p9ToH2Pt y)) q := by
  have hpi := h2_contactSymplect_pi φ2 c2 hq hc2
  simp only [f1ContactSymplect] at hpi ⊢
  rw [hpi.2.1, hpi.2.2]; congr 1; rw [mul_inv_rev]; ring

private lemma h2_contactPath_liouville
    {φ : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ} {r_big : ℝ}
    (hφ_ana : AnalyticOnNhd ℂ φ (Metric.ball (0 : H2ContactPt) r_big))
    (hc_ana : AnalyticOnNhd ℂ c (Metric.ball (0 : H2ContactPt) r_big))
    (hc_ne : ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, c x ≠ 0)
    (hcont : ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, ∀ v : H2ContactPt,
      h2Alpha (φ x) (fderiv ℂ φ x v) = c x * h2Alpha x v) :
    let Φ : F1PhasePt → F1PhasePt := fun q =>
      f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    ∀ q ∈ h2ConicTube 0 r_big, ∀ v : F1PhasePt,
      ∑ i : Fin 3, (Φ q).2 i * fderiv ℂ (fun w => (Φ w).1 i) q v = ∑ i : Fin 3, q.2 i * v.1 i := by
  intro Φ q hq v
  let pi : F1PhasePt → H2ContactPt := fun w => p9ToH2Pt (f1PhaseToContact w)
  have hpi_ball : ∀ w ∈ h2ConicTube 0 r_big, pi w ∈ Metric.ball (0 : H2ContactPt) r_big :=
    fun w hw => by simpa [pi, Metric.mem_ball, dist_zero_right] using hw.2
  have htheta_pi : ∀ (w : F1PhasePt) (hw : w ∈ f1ConicSector) (u : F1PhasePt),
      w.2 0 * h2Alpha (pi w) (fderiv ℂ pi w u) = ∑ i : Fin 3, w.2 i * u.1 i := fun w hw u => by
    have hpi_d := (h2_pi_ana hw).differentiableAt.hasFDerivAt
    have h1 := ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp w hpi_d).unique
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    have h2 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).hasFDerivAt.comp w hpi_d).unique
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    have h3 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).hasFDerivAt.comp w hpi_d).unique
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    have h0 : w.2 0 ≠ 0 := hw
    have hc1 : (fderiv ℂ pi w u).1 = u.1 0 := congrArg (fun L => L u) h1
    have hc2 : (fderiv ℂ pi w u).2.1 0 = u.1 1 := congrArg (fun L => L u) h2
    have hc3 : (fderiv ℂ pi w u).2.1 1 = u.1 2 := congrArg (fun L => L u) h3
    have hp0 : (pi w).2.2 0 = w.2 1 / w.2 0 := by simp [pi, p9ToH2Pt, f1PhaseToContact]
    have hp1 : (pi w).2.2 1 = w.2 2 / w.2 0 := by simp [pi, p9ToH2Pt, f1PhaseToContact]
    simp only [h2Alpha, hc1, hc2, hc3, hp0, hp1, Fin.sum_univ_three]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
  have hΦ_ana : AnalyticAt ℂ Φ q := by
    have hφ_pi := (hφ_ana _ (hpi_ball q hq)).comp (h2_pi_ana hq.1)
    have hc_pi := (hc_ana _ (hpi_ball q hq)).comp (h2_pi_ana hq.1)
    have hp0 := ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have ht := (hc_pi.inv (hc_ne _ (hpi_ball q hq))).mul hp0
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h2_contactPt_coords_ana hφ_pi
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΦ_fd := hΦ_ana.differentiableAt.hasFDerivAt
  have hcomp_c : ∀ i : Fin 3, fderiv ℂ (fun w => (Φ w).1 i) q v = (fderiv ℂ Φ q v).1 i := fun i =>
    congrArg (fun L => L v) ((((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_fd).fderiv)
  simp_rw [hcomp_c]
  have hc_q := hc_ne _ (hpi_ball q hq)
  have hpm := h2_contactSymplect_pi φ c hq.1 hc_q
  rw [← htheta_pi (Φ q) hpm.1 (fderiv ℂ Φ q v)]
  have hpi_comp : fderiv ℂ pi (Φ q) (fderiv ℂ Φ q v) = fderiv ℂ φ (pi q) (fderiv ℂ pi q v) := by
    have h1 := (h2_pi_ana hpm.1).differentiableAt.hasFDerivAt.comp q hΦ_fd
    have h2 := (hφ_ana _ (hpi_ball q hq)).differentiableAt.hasFDerivAt.comp q (h2_pi_ana hq.1).differentiableAt.hasFDerivAt
    have hev : pi ∘ Φ =ᶠ[𝓝 q] φ ∘ pi := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨h2ConicTube 0 r_big, (h2_conicTube_basics 0 r_big).1.mem_nhds hq, fun w hw =>
        (h2_contactSymplect_pi φ c hw.1 (hc_ne _ (hpi_ball w hw))).2.1⟩
    exact congrArg (fun L => L v) (h1.unique (h2.congr_of_eventuallyEq hev))
  have hpm1 : pi (Φ q) = φ (pi q) := hpm.2.1
  have hpm2 : (Φ q).2 0 = (c (pi q))⁻¹ * q.2 0 := hpm.2.2
  rw [hpi_comp, hpm1, hpm2, hcont _ (hpi_ball q hq) (fderiv ℂ pi q v)]
  have hcancel : (c (pi q))⁻¹ * q.2 0 * (c (pi q) * h2Alpha (pi q) (fderiv ℂ pi q v)) =
      q.2 0 * h2Alpha (pi q) (fderiv ℂ pi q v) := by field_simp [hc_q]
  rw [hcancel, htheta_pi q hq.1 v]

private lemma h2_contactPath_ode {D_t : Set ℂ} {U_big : Set F1PhasePt}
    (hODt : IsOpen D_t) (hOU : IsOpen U_big)
    {Φ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ_ana : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => Φ p.1 p.2) (D_t ×ˢ U_big))
    (hLiouville : ∀ t ∈ D_t, ∀ q ∈ U_big, ∀ v : F1PhasePt,
      ∑ i : Fin 3, (Φ t q).2 i * fderiv ℂ (fun w => (Φ t w).1 i) q v = ∑ i : Fin 3, q.2 i * v.1 i) :
    let H : ℂ → F1PhasePt → ℂ := fun t q => ∑ i : Fin 3, (Φ t q).2 i * deriv (fun τ => (Φ τ q).1 i) t
    ∀ t ∈ D_t, ∀ q ∈ U_big, ∀ i : Fin 3,
      HasDerivAt (fun τ => (Φ τ q).1 i) (f1Poisson (H t) (fun w => (Φ t w).1 i) q) t ∧
      HasDerivAt (fun τ => (Φ τ q).2 i) (f1Poisson (H t) (fun w => (Φ t w).2 i) q) t := by
  intro H t ht q hq
  let F : ℂ × F1PhasePt → F1PhasePt := fun p => Φ p.1 p.2
  let ω : F1PhasePt → F1PhasePt → ℂ := fun u v => ∑ j : Fin 3, (u.2 j * v.1 j - u.1 j * v.2 j)
  have hω_nondeg : ∀ w : F1PhasePt, (∀ u : F1PhasePt, ω u w = 0) → w = 0 := fun w hw => by
    apply Prod.ext
    · funext i
      have h := hw (0, Pi.single i 1)
      simp only [ω, Pi.zero_apply, zero_mul, sub_zero] at h
      rwa [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_mul] at h
    · funext i
      have h := hw (Pi.single i 1, 0)
      simp only [ω, Pi.zero_apply, zero_mul, zero_sub] at h
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_mul] at h
      exact neg_eq_zero.mp h
  have hF1_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => (F p).1 j) (D_t ×ˢ U_big) :=
    fun j p hp => (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
  have hF2_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => (F p).2 j) (D_t ×ˢ U_big) :=
    fun j p hp => (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
  have hDF_at : HasFDerivAt (Φ t) (fderiv ℂ (Φ t) q) q :=
    (AnalyticAt.comp (f := fun w : F1PhasePt => (t, w)) (hΦ_ana (t, q) ⟨ht, hq⟩)
      (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
  have hDF_c1 : ∀ (j : Fin 3) (v : F1PhasePt),
      (fderiv ℂ (Φ t) q v).1 j = fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) := fun j v => by
    rw [h2_fderiv_mk_right (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt v]
    have h2 := (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (0, v)) h2).symm
  have hDF_c2 : ∀ (j : Fin 3) (v : F1PhasePt),
      (fderiv ℂ (Φ t) q v).2 j = fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v) := fun j v => by
    rw [h2_fderiv_mk_right (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt v]
    have h2 := (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (0, v)) h2).symm
  have hsymp : ∀ u v : F1PhasePt, ω (fderiv ℂ (Φ t) q u) (fderiv ℂ (Φ t) q v) = ω u v := fun u v => by
    have hdiff_L : ∀ a b : F1PhasePt,
        ∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (0, a) * fderiv ℂ (fun p => (F p).1 j) (t, q) (0, b) +
          (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, b)) (t, q) (0, a)) =
        ∑ j : Fin 3, a.2 j * b.1 j := fun a b => by
      have hLHS_eq : (fun w : F1PhasePt =>
          ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (0, b)) =ᶠ[𝓝 q]
          fun w => ∑ j : Fin 3, w.2 j * b.1 j :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_big, hOU.mem_nhds hq, fun w hw => by
          dsimp only; rw [← hLiouville t ht w hw b]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
          exact (h2_fderiv_mk_right (hF1_ana j (t, w) ⟨ht, hw⟩).differentiableAt b).symm⟩
      have hfdL : HasFDerivAt
          (fun w : F1PhasePt => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (0, b))
          (∑ j : Fin 3,
            ((F (t, q)).2 j • ((fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, b)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)) +
             (fderiv ℂ (fun z => (F z).1 j) (t, q) (0, b)) • ((fderiv ℂ (fun p => (F p).2 j) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)))) q :=
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
          ((hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q)).mul
            ((DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
              (0, b)).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q))
      have hfdR := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        (((ContinuousLinearMap.proj (R := ℂ) j).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q)).mul_const (b.1 j)
      have huniq := congrArg (fun L => L a) (hfdL.unique (hfdR.congr_of_eventuallyEq hLHS_eq))
      simp only [sum_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul] at huniq
      exact ((Finset.sum_congr rfl fun j _ => by ring).trans huniq).trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    simp only [ω, hDF_c1, hDF_c2]
    have hsub := congrArg₂ (· - ·) (hdiff_L u v) (hdiff_L v u)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hsub
    refine Eq.trans ?_ (hsub.trans (Finset.sum_congr rfl fun j _ => by ring))
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm_j : fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, u)) (t, q) (0, v) =
        fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (0, u) :=
      DirectionalDerivatives.directional_commute (hF1_ana j (t, q) ⟨ht, hq⟩) (0, v) (0, u)
    rw [hcomm_j]; ring
  have hDF_surj : Function.Surjective (fderiv ℂ (Φ t) q) :=
    LinearMap.injective_iff_surjective.mp fun u1 u2 heq => by
      have hsub0 : fderiv ℂ (Φ t) q (u1 - u2) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      exact sub_eq_zero.mp (hω_nondeg (u1 - u2) fun v => by rw [← hsymp v (u1 - u2), hsub0]; simp [ω])
  let dF_t : F1PhasePt := fderiv ℂ F (t, q) (1, 0)
  have hdF_t1 : ∀ j : Fin 3, dF_t.1 j = fderiv ℂ (fun p => (F p).1 j) (t, q) (1, 0) := fun j =>
    (congrArg (fun L => L (1, 0)) ((((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv)).symm
  have hdF_t2 : ∀ j : Fin 3, dF_t.2 j = fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) := fun j =>
    (congrArg (fun L => L (1, 0)) ((((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv)).symm
  have hH_deriv_eq : ∀ v : F1PhasePt, fderiv ℂ (H t) q v = ω (fderiv ℂ (Φ t) q v) dF_t := fun v => by
    have hH_ev : H t =ᶠ[𝓝 q]
        fun w => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (1, 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_big, hOU.mem_nhds hq, fun w hw =>
        Finset.sum_congr rfl fun j _ => congrArg _ (h2_hasDerivAt_mk_left_comp (hF1_ana j (t, w) ⟨ht, hw⟩).differentiableAt).deriv⟩
    have hfdH_at : HasFDerivAt
        (fun w : F1PhasePt => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (1, 0))
        (∑ j : Fin 3,
          ((F (t, q)).2 j • ((fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)) +
           (fderiv ℂ (fun z => (F z).1 j) (t, q) (1, 0)) • ((fderiv ℂ (fun p => (F p).2 j) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)))) q :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        ((hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q)).mul
          ((DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
            (1, 0)).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q))
    have hLiouv_ev : (fun τ : ℂ =>
        ∑ j : Fin 3, (F (τ, q)).2 j * fderiv ℂ (fun z => (F z).1 j) (τ, q) (0, v)) =ᶠ[𝓝 t]
        fun _ => ∑ j : Fin 3, q.2 j * v.1 j :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hODt.mem_nhds ht, fun τ hτ => by
        dsimp only; rw [← hLiouville τ hτ q hq v]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
        exact (h2_fderiv_mk_right (hF1_ana j (τ, q) ⟨hτ, hq⟩).differentiableAt v).symm⟩
    have hLiouv_dt : (∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) *
          fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) +
        (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0))) = 0 :=
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        (h2_hasDerivAt_mk_left_comp (hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt).mul
          (h2_hasDerivAt_mk_left_comp (DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
            (0, v)).differentiableAt)).unique
        ((hasDerivAt_const t _).congr_of_eventuallyEq hLiouv_ev)
    rw [hH_ev.fderiv_eq, hfdH_at.fderiv]
    simp only [sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul, ω, hDF_c1, hDF_c2, hdF_t1, hdF_t2]
    have hsub : (∑ j : Fin 3, ((F (t, q)).2 j *
          fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q) (0, v) +
        fderiv ℂ (fun p => (F p).1 j) (t, q) (1, 0) * fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v))) -
      (∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) *
          fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) +
        (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0))) =
      ∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v) * fderiv ℂ (fun p => (F p).1 j) (t, q) (1, 0) -
        fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) * fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm_j : fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0) =
          fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q) (0, v) :=
        DirectionalDerivatives.directional_commute (hF1_ana j (t, q) ⟨ht, hq⟩) (1, 0) (0, v)
      rw [hcomm_j]; ring
    rw [hLiouv_dt, sub_zero] at hsub; exact hsub
  let XH : F1PhasePt := (fun j => f1DP j (H t) q, fun j => -f1DY j (H t) q)
  have hvec_eq : dF_t = fderiv ℂ (Φ t) q XH := sub_eq_zero.mp (hω_nondeg _ fun u => by
    obtain ⟨v, rfl⟩ := hDF_surj u
    have hlin : ω (fderiv ℂ (Φ t) q v) (dF_t - fderiv ℂ (Φ t) q XH) =
        ω (fderiv ℂ (Φ t) q v) dF_t - ω (fderiv ℂ (Φ t) q v) (fderiv ℂ (Φ t) q XH) := by
      simp only [ω, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, ← hH_deriv_eq v, hsymp v XH, h2_fderiv_F1PhasePt_expand]
    simp only [ω, XH, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun j _ => by ring)
  intro i
  refine ⟨(h2_hasDerivAt_mk_left_comp (hF1_ana i (t, q) ⟨ht, hq⟩).differentiableAt).congr_deriv ?_,
    (h2_hasDerivAt_mk_left_comp (hF2_ana i (t, q) ⟨ht, hq⟩).differentiableAt).congr_deriv ?_⟩
  · rw [← hdF_t1 i, hvec_eq]
    have h1 := (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDF_at).fderiv
    rw [show (fderiv ℂ (Φ t) q XH).1 i = fderiv ℂ (fun w => (Φ t w).1 i) q XH from
      (congrArg (fun L => L XH) h1).symm, h2_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← hdF_t2 i, hvec_eq]
    have h1 := (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDF_at).fderiv
    rw [show (fderiv ℂ (Φ t) q XH).2 i = fderiv ℂ (fun w => (Φ t w).2 i) q XH from
      (congrArg (fun L => L XH) h1).symm, h2_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun j _ => by ring


private lemma h2_contactPath_isClassicalTubeFlow (hF6 : T_f_6_tube_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {r_src r_tgt r_big : ℝ}
    {φ ψ : ℂ → E → H2ContactPt → H2ContactPt} {c : ℂ → E → H2ContactPt → ℂ}
    (hDt : h2IsStarTimeDom D_t) (hOΩ : IsOpen Ω_μ) (hr_tgt_big : r_tgt ≤ r_big)
    (hφ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => φ x.1 x.2.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r_big))
    (hψ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => ψ x.1 x.2.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r_src))
    (hc_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => c x.1 x.2.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r_big))
    (hc_ne : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, c t μ x ≠ 0)
    (hφ0 : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, φ 0 μ x = x)
    (hψ0 : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_src, ψ 0 μ x = x)
    (hφ_maps : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_tgt,
      φ t μ x ∈ Metric.ball (0 : H2ContactPt) r_src ∧ ψ t μ (φ t μ x) = x)
    (hψ_maps : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ Metric.ball (0 : H2ContactPt) r_src,
      ψ t μ z ∈ Metric.ball (0 : H2ContactPt) r_big ∧ φ t μ (ψ t μ z) = z)
    (hcont : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, ∀ v : H2ContactPt,
      h2Alpha (φ t μ x) (fderiv ℂ (φ t μ) x v) = c t μ x * h2Alpha x v) :
    let U_src := h2ConicTube 0 r_src
    let U_tgt := h2ConicTube 0 r_tgt
    let U_big := h2ConicTube 0 r_big
    let Φ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ q =>
      f1ContactSymplect (fun y => h2ToP9Pt (φ t μ (p9ToH2Pt y))) (fun y => c t μ (p9ToH2Pt y)) q
    let Ψ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ z =>
      f1ContactSymplect (fun y => h2ToP9Pt (ψ t μ (p9ToH2Pt y)))
        (fun y => (c t μ (ψ t μ (p9ToH2Pt y)))⁻¹) z
    let H : ℂ → E → F1PhasePt → ℂ := fun t μ q =>
      ∑ i : Fin 3, (Φ t μ q).2 i * deriv (fun τ => (Φ τ μ q).1 i) t
    let B : ℂ → E → F1ZSym := fun t μ => f1OfDrop 1 (f1SkewLift (H t μ))
    h2IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ ∧
    h2FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x => B x.1 x.2) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) := by
  intro U_src U_tgt U_big Φ Ψ H B
  have hb_src := h2_conicTube_basics 0 r_src
  have hb_tgt := h2_conicTube_basics 0 r_tgt
  have hb_big := h2_conicTube_basics 0 r_big
  have hsub_tb : U_tgt ⊆ U_big := fun q hq => ⟨hq.1, hq.2.trans_le hr_tgt_big⟩
  let pi : F1PhasePt → H2ContactPt := fun q => p9ToH2Pt (f1PhaseToContact q)
  have hpi_ball : ∀ {r : ℝ} {q : F1PhasePt}, q ∈ h2ConicTube 0 r → pi q ∈ Metric.ball (0 : H2ContactPt) r :=
    fun hq => by simpa [pi, Metric.mem_ball, dist_zero_right] using hq.2
  have hc_0_one : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, c 0 μ x = 1 := fun μ hμ x hx => by
    have hev : φ 0 μ =ᶠ[𝓝 x] id := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hx, fun y hy => hφ0 μ hμ y hy⟩
    have h1 := hcont 0 hDt.2.1 μ hμ x hx (1, 0, 0)
    rw [hφ0 μ hμ x hx, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at h1
    simpa [h2Alpha] using h1.symm
  have hΦ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro x hx
    have hpi_x : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2)) x :=
      h2_analyticAt_prod analyticAt_fst
        (h2_analyticAt_prod (h2_ana_snd_fst x)
          (AnalyticAt.comp (g := pi) (f := fun w : ℂ × E × F1PhasePt => w.2.2) (h2_pi_ana hx.2.2.1) (h2_ana_snd_snd x)))
    have hφ_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hφ_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hc_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hc_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hp0 := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).analyticAt x
    have ht := (hc_x.inv (hc_ne x.1 hx.1 x.2.1 hx.2.1 _ (hpi_ball hx.2.2))).mul hp0
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h2_contactPt_coords_ana hφ_x
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΨ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) := by
    intro x hx
    have hpi_x : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2)) x :=
      h2_analyticAt_prod analyticAt_fst
        (h2_analyticAt_prod (h2_ana_snd_fst x)
          (AnalyticAt.comp (g := pi) (f := fun w : ℂ × E × F1PhasePt => w.2.2) (h2_pi_ana hx.2.2.1) (h2_ana_snd_snd x)))
    have hψ_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hψ_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hc_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, ψ w.1 w.2.1 (pi w.2.2)))
      (hc_ana _ ⟨hx.1, hx.2.1, (hψ_maps x.1 hx.1 x.2.1 hx.2.1 _ (hpi_ball hx.2.2)).1⟩)
      (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod (h2_ana_snd_fst _) hψ_x))
    have hp0 := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).analyticAt x
    have ht_raw : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        c w.1 w.2.1 (ψ w.1 w.2.1 (pi w.2.2)) * w.2.2.2 0) x := hc_x.mul hp0
    have ht : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        ((c w.1 w.2.1 (ψ w.1 w.2.1 (pi w.2.2)))⁻¹)⁻¹ * w.2.2.2 0) x :=
      ht_raw.congr (Filter.Eventually.of_forall fun _ => by dsimp only; rw [inv_inv])
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h2_contactPt_coords_ana hψ_x
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΦ_scale : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ lam : ℂ, lam ≠ 0 →
      Φ t μ (q.1, lam • q.2) = ((Φ t μ q).1, lam • (Φ t μ q).2) := fun _ _ _ _ q _ lam hlam => by
    apply Prod.ext
    · simp only [Φ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale q hlam]
    · funext i; fin_cases i <;> simp [Φ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale q hlam] <;> ring
  have hΨ_scale : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, ∀ lam : ℂ, lam ≠ 0 →
      Ψ t μ (z.1, lam • z.2) = ((Ψ t μ z).1, lam • (Ψ t μ z).2) := fun _ _ _ _ z _ lam hlam => by
    apply Prod.ext
    · simp only [Ψ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale z hlam]
    · funext i; fin_cases i <;> simp [Ψ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale z hlam] <;> ring
  have hH_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => H x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro x hx
    refine h2_analyticAt_sum _ _ _ fun i _ => ?_
    have hΦ1 : AnalyticOnNhd ℂ (fun p : ℂ × E × F1PhasePt => (Φ p.1 p.2.1 p.2.2).1 i) (D_t ×ˢ Ω_μ ×ˢ U_big) :=
      fun p hp => (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
    have hΦ2 : AnalyticAt ℂ (fun p : ℂ × E × F1PhasePt => (Φ p.1 p.2.1 p.2.2).2 i) x :=
      (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana x hx)
    have hev : (fun p : ℂ × E × F1PhasePt => deriv (fun τ => (Φ τ p.2.1 p.2.2).1 i) p.1) =ᶠ[𝓝 x]
        fun p => fderiv ℂ (fun z : ℂ × E × F1PhasePt => (Φ z.1 z.2.1 z.2.2).1 i) p (1, 0, 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t ×ˢ Ω_μ ×ˢ U_big, (hDt.1.prod (hOΩ.prod hb_big.1)).mem_nhds hx,
        fun p hp => (h2_hasDerivAt_mk_left_comp (hΦ1 p hp).differentiableAt).deriv⟩
    exact hΦ2.mul ((DirectionalDerivatives.analyticAt_directional (hΦ1 x hx) (1, 0, 0)).congr hev.symm)
  have hH_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1IsHomog 1 U_big (H t μ) := fun t ht μ hμ q hq lam hlam => by
    simp only [H, zpow_one, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (Φ t μ (q.1, lam • q.2)).2 i = lam * (Φ t μ q).2 i := by rw [hΦ_scale t ht μ hμ q hq lam hlam]; rfl
    have hev : (fun τ => (Φ τ μ (q.1, lam • q.2)).1 i) =ᶠ[𝓝 t] fun τ => (Φ τ μ q).1 i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hDt.1.mem_nhds ht, fun τ hτ => by dsimp only; rw [hΦ_scale τ hτ μ hμ q hq lam hlam]⟩
    rw [h2, hev.deriv_eq]; ring
  have hB := hF6.2.2.1 (ℂ × E) (D_t ×ˢ Ω_μ) U_big (fun x => H x.1 x.2) (hDt.1.prod hOΩ) hb_big.1 hb_big.2.1
    (fun p hp => AnalyticAt.comp (f := fun z : (ℂ × E) × F1PhasePt => (z.1.1, z.1.2, z.2))
      (hH_ana (p.1.1, p.1.2, p.2) ⟨hp.1.1, hp.1.2, hp.2⟩)
      (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst)
        (h2_analyticAt_prod (analyticAt_snd.comp analyticAt_fst) analyticAt_snd)))
    (fun x hx => hH_hom x.1 hx.1 x.2 hx.2)
  refine ⟨⟨hDt, hOΩ, hb_src.1, hb_src.2.1, hb_tgt.1, hb_tgt.2.1, hb_big.1, hb_big.2.1, hsub_tb,
      hH_ana, hH_hom, hΦ_ana, hΨ_ana, ?_, ?_, ?_, ?_, hΦ_scale, hΨ_scale, ?_⟩,
    hB.1, fun t ht μ hμ => hB.2.1 (t, μ) ⟨ht, hμ⟩, fun t ht μ hμ => hB.2.2 (t, μ) ⟨ht, hμ⟩⟩
  · intro t ht μ hμ q hq
    have hc_q := hc_ne t ht μ hμ _ (hpi_ball (hsub_tb hq))
    have hpm := h2_contactSymplect_pi (φ t μ) (c t μ) hq.1 hc_q
    refine ⟨⟨hpm.1, by show ‖pi (Φ t μ q) - 0‖ < r_src; dsimp only [pi, Φ]; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using (hφ_maps t ht μ hμ _ (hpi_ball hq)).1⟩, ?_⟩
    dsimp only [Ψ, Φ]; rw [h2_contactSymplect_comp (ψ t μ) (φ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) (c t μ) hq.1 hc_q]
    simp only [f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (ψ t μ (φ t μ (pi q)))) (((c t μ (ψ t μ (φ t μ (pi q))))⁻¹ * c t μ (pi q))⁻¹ * q.2 0) = q
    rw [(hφ_maps t ht μ hμ _ (hpi_ball hq)).2, inv_mul_cancel₀ hc_q, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hq.1
  · intro t ht μ hμ z hz
    have hψz := hψ_maps t ht μ hμ _ (hpi_ball hz)
    have hc_ψz := hc_ne t ht μ hμ _ hψz.1
    have hpm := h2_contactSymplect_pi (ψ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero hc_ψz)
    refine ⟨⟨hpm.1, by show ‖pi (Ψ t μ z) - 0‖ < r_big; dsimp only [pi, Ψ]; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hψz.1⟩, ?_⟩
    dsimp only [Φ, Ψ]; rw [h2_contactSymplect_comp (φ t μ) (ψ t μ) (c t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero hc_ψz)]
    simp only [f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (φ t μ (ψ t μ (pi z)))) ((c t μ (ψ t μ (pi z)) * (c t μ (ψ t μ (pi z)))⁻¹)⁻¹ * z.2 0) = z
    rw [hψz.2, mul_inv_cancel₀ hc_ψz, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hz.1
  · intro μ hμ q hq
    simp only [Φ, f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (φ 0 μ (pi q))) ((c 0 μ (pi q))⁻¹ * q.2 0) = q
    rw [hφ0 μ hμ _ (hpi_ball hq), hc_0_one μ hμ _ (hpi_ball hq), inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hq.1
  · intro μ hμ z hz
    simp only [Ψ, f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (ψ 0 μ (pi z))) (((c 0 μ (ψ 0 μ (pi z)))⁻¹)⁻¹ * z.2 0) = z
    rw [hψ0 μ hμ _ (hpi_ball hz), hc_0_one μ hμ _ (by have := (hψ_maps 0 hDt.2.1 μ hμ _ (hpi_ball hz)).1; rwa [hψ0 μ hμ _ (hpi_ball hz)] at this),
      inv_one, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hz.1
  · intro t ht μ hμ q hq
    exact h2_contactPath_ode hDt.1 hb_big.1
      (fun p hp => AnalyticAt.comp (f := fun z : ℂ × F1PhasePt => (z.1, μ, z.2))
        (hΦ_ana (p.1, μ, p.2) ⟨hp.1, hμ, hp.2⟩)
        (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const analyticAt_snd)))
      (fun τ hτ => h2_contactPath_liouville
        (fun x hx => AnalyticAt.comp (f := fun y : H2ContactPt => (τ, μ, y)) (hφ_ana (τ, μ, x) ⟨hτ, hμ, hx⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id)))
        (fun x hx => AnalyticAt.comp (f := fun y : H2ContactPt => (τ, μ, y)) (hc_ana (τ, μ, x) ⟨hτ, hμ, hx⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id)))
        (hc_ne τ hτ μ hμ) (hcont τ hτ μ hμ)) t ht q hq


private lemma h2_tube_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {μ0 : E} {R_t' r_dom r_out : ℝ}
    {φ ψ : ℂ → E → H2ContactPt → H2ContactPt}
    (hODt : IsOpen D_t) (hOΩ : IsOpen Ω) (hμ0 : μ0 ∈ Ω) (hRt'_pos : 0 ≤ R_t')
    (hKsub : Metric.closedBall (0 : ℂ) R_t' ⊆ D_t) (hr_dom : 0 < r_dom) (hr_out : 0 < r_out)
    (hφ_cont : ContinuousOn (fun p : ℂ × E × H2ContactPt => φ p.1 p.2.1 p.2.2)
      (D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom))
    (hψ_cont : ContinuousOn (fun p : ℂ × E × H2ContactPt => ψ p.1 p.2.1 p.2.2)
      (D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom))
    (hφ0 : ∀ t ∈ D_t, ∀ μ ∈ Ω, φ t μ 0 = 0) (hψ0 : ∀ t ∈ D_t, ∀ μ ∈ Ω, ψ t μ 0 = 0) :
    ∃ (Ω' : Set E) (r_in : ℝ),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < r_in ∧ r_in ≤ r_dom ∧ r_in ≤ r_out ∧
      ∀ t ∈ Metric.closedBall (0 : ℂ) R_t', ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) r_in,
        φ t μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧
        ψ t μ x ∈ Metric.ball (0 : H2ContactPt) r_out := by
  let Kt : Set ℂ := Metric.closedBall (0 : ℂ) R_t'
  have hOprod : IsOpen (D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom) :=
    hODt.prod (hOΩ.prod Metric.isOpen_ball)
  have hpt : ∀ t ∈ Kt, ∃ (Wt : Set ℂ) (Vt : Set E) (rt : ℝ),
      IsOpen Wt ∧ t ∈ Wt ∧ IsOpen Vt ∧ μ0 ∈ Vt ∧ Vt ⊆ Ω ∧ 0 < rt ∧ rt ≤ r_dom ∧ rt ≤ r_out ∧
      ∀ s ∈ Wt, ∀ μ ∈ Vt, ∀ x ∈ Metric.ball (0 : H2ContactPt) rt,
        φ s μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧ ψ s μ x ∈ Metric.ball (0 : H2ContactPt) r_out := by
    intro t ht
    have hmem : (t, μ0, (0 : H2ContactPt)) ∈ D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom :=
      ⟨hKsub ht, hμ0, by simp [hr_dom]⟩
    have hpre1 := (hφ_cont.continuousAt (hOprod.mem_nhds hmem)).preimage_mem_nhds
      ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_out)).mem_nhds (by rw [hφ0 t (hKsub ht) μ0 hμ0]; simp [hr_out]))
    have hpre2 := (hψ_cont.continuousAt (hOprod.mem_nhds hmem)).preimage_mem_nhds
      ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_out)).mem_nhds (by rw [hψ0 t (hKsub ht) μ0 hμ0]; simp [hr_out]))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hOprod.mem_nhds hmem) (Filter.inter_mem hpre1 hpre2))
    let rt : ℝ := min (min δ r_dom) r_out
    refine ⟨Metric.ball t δ, Metric.ball μ0 δ ∩ Ω, rt, Metric.isOpen_ball, Metric.mem_ball_self hδpos,
      Metric.isOpen_ball.inter hOΩ, ⟨Metric.mem_ball_self hδpos, hμ0⟩, Set.inter_subset_right,
      lt_min (lt_min hδpos hr_dom) hr_out, (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _,
      fun s hs μ hμ x hx => by
        have hdist : dist (s, μ, x) (t, μ0, (0 : H2ContactPt)) < δ := by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_lt (Metric.mem_ball.mp hs) (max_lt (Metric.mem_ball.mp hμ.1)
            ((Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
        exact (hδsub (Metric.mem_ball.mpr hdist)).2⟩
  choose Wt Vt rt hOWt htWt hOVt hμVt hVtΩ hrt_pos hrt_dom hrt_out hmaps using hpt
  obtain ⟨sfin, hsfin⟩ := (isCompact_closedBall (0 : ℂ) R_t').elim_finite_subcover
    (fun t : Kt => Wt t.1 t.2) (fun t => hOWt t.1 t.2) (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htWt t ht⟩)
  have hsne : sfin.Nonempty := by
    have hm := hsfin (by simp [Kt, hRt'_pos] : (0 : ℂ) ∈ Kt); simp only [Set.mem_iUnion] at hm
    obtain ⟨a, ha, _⟩ := hm; exact ⟨a, ha⟩
  have ha0_ex : ∃ a, a ∈ sfin := hsne
  rcases ha0_ex with ⟨a0, ha0⟩
  refine ⟨Ω ∩ ⋂ a ∈ sfin, Vt a.1 a.2, sfin.inf' hsne (fun a => rt a.1 a.2),
    hOΩ.inter (isOpen_biInter_finset fun a _ => hOVt a.1 a.2),
    ⟨hμ0, Set.mem_iInter₂.mpr fun a _ => hμVt a.1 a.2⟩, Set.inter_subset_left,
    (Finset.lt_inf'_iff hsne).mpr fun a _ => hrt_pos a.1 a.2,
    (Finset.inf'_le (fun a => rt a.1 a.2) ha0).trans (hrt_dom a0.1 a0.2),
    (Finset.inf'_le (fun a => rt a.1 a.2) ha0).trans (hrt_out a0.1 a0.2),
    fun t ht μ hμ x hx => ?_⟩
  have hm := hsfin ht; simp only [Set.mem_iUnion] at hm; obtain ⟨a, ha, htWa⟩ := hm
  exact hmaps a.1 a.2 t htWa μ (Set.mem_iInter₂.mp hμ.2 a ha) x
    (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (Finset.inf'_le (fun b => rt b.1 b.2) ha)))


private lemma h2_weightedPath_param_analytic (hFac : T_h_2_contact_factor_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {ρ : ℝ} {R : E → H2ContactPt → H2ContactPt} (hOΩ : IsOpen Ω) (hρ : 0 < ρ)
    (hR_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => R p.1 p.2) (Ω ×ˢ Metric.ball (0 : H2ContactPt) ρ))
    (hR_id : ∀ μ ∈ Ω, h2HasWeightedLeadingId (R μ)) :
    let r : ℝ := ρ / 8
    0 < r ∧
    (∀ p ∈ Metric.ball (0 : ℂ) 2 ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r,
      h2WeightDil p.1 p.2.2 ∈ Metric.ball (0 : H2ContactPt) ρ) ∧
    AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => h2WeightedPath (R p.2.1) p.1 p.2.2)
      (Metric.ball (0 : ℂ) 2 ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r) := by
  dsimp only
  let r : ℝ := ρ / 8; have hr : 0 < r := by positivity
  let Om : Set (ℂ × E × H2ContactPt) := Metric.ball (0 : ℂ) 2 ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r
  have hmaps : ∀ p ∈ Om, h2WeightDil p.1 p.2.2 ∈ Metric.ball (0 : H2ContactPt) ρ := fun p hp => by
    have hp1 : ‖p.1‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
    have hsp : max (‖p.1‖ ^ 2) ‖p.1‖ ≤ 4 := max_le (by have := pow_le_pow_left₀ (norm_nonneg _) hp1.le 2; linarith) (by linarith)
    have hx : ‖p.2.2‖ < ρ / 8 := by simpa [Metric.mem_ball, dist_zero_right, r] using hp.2.2
    simp only [Metric.mem_ball, dist_zero_right]
    calc ‖h2WeightDil p.1 p.2.2‖ ≤ max (‖p.1‖ ^ 2) ‖p.1‖ * ‖p.2.2‖ := h2_weightDil_norm_le p.1 p.2.2
      _ ≤ 4 * (ρ / 8) := mul_le_mul hsp hx.le (norm_nonneg _) (by norm_num)
      _ < ρ := by linarith
  have hcomp_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => R p.2.1 (h2WeightDil p.1 p.2.2)) Om := fun p hp =>
    AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.2.1, h2WeightDil z.1 z.2.2)) (hR_ana _ ⟨hp.2.1, hmaps p hp⟩)
      (h2_analyticAt_prod (h2_ana_snd_fst _)
        (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.2)) (h2_weightDil_ana p.1 p.2.2)
          (h2_analyticAt_prod analyticAt_fst (h2_ana_snd_snd _))))
  have hdil0 : ∀ x : H2ContactPt, h2WeightDil 0 x = 0 := fun x => Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hpt_cont0 : ∀ μ ∈ Ω, ∀ x ∈ Metric.ball (0 : H2ContactPt) r, ContinuousAt (fun s : ℂ => h2WeightedPath (R μ) s x) 0 := fun μ hμ x hx => by
    have hpw := hFac.2.2.2.2.2 (R μ) 2 ρ (hR_id μ hμ) (by norm_num : (0 : ℝ) < 2) hρ
      (fun y hy => AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hR_ana (μ, y) ⟨hμ, hy⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id))
    rw [show ρ / (2 * max ((2 : ℝ) ^ 2) 2) = r by dsimp only [r]; congr 1; norm_num] at hpw
    exact (AnalyticAt.comp (f := fun s : ℂ => (s, x)) (hpw.2.2.1 (0, x) ⟨Metric.mem_ball_self (by norm_num), hx⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt
  have hlim_eq : ∀ {f1 f2 : ℂ → ℂ}, ContinuousAt f1 0 → ContinuousAt f2 0 →
      (∀ s ∈ Metric.ball (0 : ℂ) 2, s ≠ 0 → f1 s = f2 s) → f1 0 = f2 0 := fun {f1 f2} hc1 hc2 hne => by
    have hev : ∀ᶠ n : ℕ in Filter.atTop, f1 (((n + 1 : ℕ) : ℂ)⁻¹) = f2 (((n + 1 : ℕ) : ℂ)⁻¹) := by
      filter_upwards with n
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hmem : (((n + 1 : ℕ) : ℂ)⁻¹) ∈ Metric.ball (0 : ℂ) 2 := by
        rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_natCast]
        exact (inv_le_one_of_one_le₀ h1).trans_lt (by norm_num : (1 : ℝ) < 2)
      exact hne _ hmem (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    have htend : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop (𝓝 (0 : ℂ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      exact ⟨N, fun n hn => by simp only [dist_zero_right, norm_inv, Complex.norm_natCast]; exact (inv_lt_comm₀ (by positivity) hε).mpr (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn : (N : ℝ) < ((n + 1 : ℕ) : ℝ)))⟩
    exact tendsto_nhds_unique (hc1.tendsto.comp htend) ((hc2.tendsto.comp htend).congr' (hev.mono fun _ hn => hn.symm))
  have hf1_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => (R p.2.1 (h2WeightDil p.1 p.2.2)).1) Om :=
    fun p hp => ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp (hcomp_ana p hp)
  obtain ⟨h1, hh1_ana, hh1_mul, _⟩ := h2_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hf1_ana
    (fun q hq => by rw [hdil0, (hR_id q.1 hq.1).2.1]; rfl)
  have hh1_0 : ∀ q ∈ Ω ×ˢ Metric.ball (0 : H2ContactPt) r, h1 (0, q) = 0 := fun ⟨μ, x⟩ ⟨hμ, hx⟩ => by
    have hval := hlim_eq
      ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hh1_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hμ, hx⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
      (continuousAt_id.mul (continuous_fst.continuousAt.comp (hpt_cont0 μ hμ x hx)))
      fun s hs hs0 => by
        dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
        rw [show (h2WeightedPath (R μ) s x).1 = (s ^ 2)⁻¹ * (R μ (h2WeightDil s x)).1 by simp [h2WeightedPath, hs0, h2WeightDil, inv_pow],
          show (R μ (h2WeightDil s x)).1 = s * h1 (s, μ, x) by simpa [smul_eq_mul] using hh1_mul (s, μ, x) ⟨hs, hμ, hx⟩,
          show s * ((s ^ 2)⁻¹ * (s * h1 (s, μ, x))) = (s ^ 2 * (s ^ 2)⁻¹) * h1 (s, μ, x) by ring,
          mul_inv_cancel₀ (pow_ne_zero 2 hs0), one_mul]
    simpa using hval
  obtain ⟨g1, hg1_ana, hg1_mul, _⟩ := h2_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hh1_ana hh1_0
  have hg1_eq : ∀ p ∈ Om, g1 p = (h2WeightedPath (R p.2.1) p.1 p.2.2).1 := fun p hp => by
    by_cases hs0 : p.1 = 0
    · rcases p with ⟨s, μ, x⟩; dsimp only at hs0 hp ⊢; subst hs0
      exact hlim_eq ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hg1_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hp.2.1, hp.2.2⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
        (continuous_fst.continuousAt.comp (hpt_cont0 μ hp.2.1 x hp.2.2)) fun s hs hsne => by
          dsimp only [Function.comp_apply]
          rw [show (h2WeightedPath (R μ) s x).1 = (s ^ 2)⁻¹ * (R μ (h2WeightDil s x)).1 by simp [h2WeightedPath, hsne, h2WeightDil, inv_pow],
            show (R μ (h2WeightDil s x)).1 = s * h1 (s, μ, x) by simpa [smul_eq_mul] using hh1_mul (s, μ, x) ⟨hs, hp.2.1, hp.2.2⟩,
            show h1 (s, μ, x) = s * g1 (s, μ, x) by simpa [smul_eq_mul] using hg1_mul (s, μ, x) ⟨hs, hp.2.1, hp.2.2⟩,
            show (s ^ 2)⁻¹ * (s * (s * g1 (s, μ, x))) = ((s ^ 2)⁻¹ * s ^ 2) * g1 (s, μ, x) by ring,
            inv_mul_cancel₀ (pow_ne_zero 2 hsne), one_mul]
    · rw [show (h2WeightedPath (R p.2.1) p.1 p.2.2).1 = (p.1 ^ 2)⁻¹ * (R p.2.1 (h2WeightDil p.1 p.2.2)).1 by simp [h2WeightedPath, hs0, h2WeightDil, inv_pow],
        show (R p.2.1 (h2WeightDil p.1 p.2.2)).1 = p.1 * h1 p by simpa [smul_eq_mul] using hh1_mul p hp,
        show h1 p = p.1 * g1 p by simpa [smul_eq_mul] using hg1_mul p hp,
        show (p.1 ^ 2)⁻¹ * (p.1 * (p.1 * g1 p)) = ((p.1 ^ 2)⁻¹ * p.1 ^ 2) * g1 p by ring,
        inv_mul_cancel₀ (pow_ne_zero 2 hs0), one_mul]
  have hdiv_c2 : ∀ proj : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => proj (h2WeightedPath (R p.2.1) p.1 p.2.2).2) Om := fun proj => by
    have hf2_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => proj (R p.2.1 (h2WeightDil p.1 p.2.2)).2) Om :=
      fun p hp => ((proj.comp (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp (hcomp_ana p hp)
    obtain ⟨g2, hg2_ana, hg2_mul, _⟩ := h2_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hf2_ana
      (fun q hq => by dsimp only; rw [hdil0, (hR_id q.1 hq.1).2.1]; exact map_zero proj)
    refine fun p hp => (hg2_ana p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Om, (Metric.isOpen_ball.prod (hOΩ.prod Metric.isOpen_ball)).mem_nhds hp, fun q hq => ?_⟩)
    by_cases hs0 : q.1 = 0
    · rcases q with ⟨s, μ, x⟩; dsimp only at hs0 hq ⊢; subst hs0
      exact hlim_eq ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hg2_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hq.2.1, hq.2.2⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
        ((proj.continuous.comp continuous_snd).continuousAt.comp (hpt_cont0 μ hq.2.1 x hq.2.2)) fun s hs hsne => by
          dsimp only [Function.comp_apply]
          rw [show (h2WeightedPath (R μ) s x).2 = s⁻¹ • (R μ (h2WeightDil s x)).2 by simp only [h2WeightedPath, hsne, ↓reduceIte]; rfl,
            map_smul, smul_eq_mul, show proj (R μ (h2WeightDil s x)).2 = s * g2 (s, μ, x) by simpa [smul_eq_mul] using hg2_mul (s, μ, x) ⟨hs, hq.2.1, hq.2.2⟩,
            inv_mul_cancel_left₀ hsne]
    · dsimp only
      rw [show (h2WeightedPath (R q.2.1) q.1 q.2.2).2 = q.1⁻¹ • (R q.2.1 (h2WeightDil q.1 q.2.2)).2 by simp only [h2WeightedPath, hs0, ↓reduceIte]; rfl,
        map_smul, smul_eq_mul, show proj (R q.2.1 (h2WeightDil q.1 q.2.2)).2 = q.1 * g2 q by simpa [smul_eq_mul] using hg2_mul q hq,
        inv_mul_cancel_left₀ hs0]
  have hq0 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  have hq1 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  have hp0 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  have hp1 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  exact ⟨hr, hmaps, fun p hp => h2_analyticAt_prod
    ((hg1_ana p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Om, (Metric.isOpen_ball.prod (hOΩ.prod Metric.isOpen_ball)).mem_nhds hp, hg1_eq⟩))
    (h2_analyticAt_prod (h2_analyticAt_fin2 (hq0 p hp) (hq1 p hp)) (h2_analyticAt_fin2 (hp0 p hp) (hp1 p hp)))⟩


private lemma h2_transOp_fam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω' : Set E} {U_in U_out : Set F1PhasePt} {m : ℤ} {b : E → H2ContactPt} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω') (hb : AnalyticOnNhd ℂ b Ω') (hOout : IsOpen U_out) (hCout : f1IsConic U_out)
    (hmaps : ∀ μ ∈ Ω', ∀ q ∈ U_out, h2ContactTransPhase (b μ) q ∈ U_in) (hP : h2FamilyIsAnalytic m Ω' U_in P) :
    h2FamilyIsAnalytic m Ω' U_out (fun μ => h2ContactTransOpLift (b μ) (P μ)) := by
  have hphase_ana : AnalyticOnNhd ℂ (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) (Ω' ×ˢ U_out) :=
    fun p hp => h2_contactTransPhase_ana_at ((hb p.1 hp.1).comp analyticAt_fst) analyticAt_snd
  refine ⟨⟨hOΩ', hOout, hCout, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hmaps μ hμ q hq),
    fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : E × F1PhasePt => (z.1, h2ContactTransPhase (b z.1) z.2))
        ((hP.1.2.2.2.2 r).1 (p.1, h2ContactTransPhase (b p.1) p.2) ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)
        (h2_analyticAt_prod analyticAt_fst (hphase_ana p hp)),
      fun μ hμ q hq c hc => by
        have hscale : h2ContactTransPhase (b μ) (q.1, c • q.2) = ((h2ContactTransPhase (b μ) q).1, c • (h2ContactTransPhase (b μ) q).2) :=
          Prod.ext rfl (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase] <;> ring)
        simp only [f1ZPiece, h2ContactTransOpLift, hscale]; exact (hP.1.2.2.2.2 r).2 μ hμ _ (hmaps μ hμ q hq) c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  let K' : Set F1PhasePt := (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) '' (S ×ˢ K)
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K' hS hSsub
    ((hS.prod hK).image_of_continuousOn (hphase_ana.continuousOn.mono (Set.prod_mono hSsub hKsub)))
    (by rintro _ ⟨⟨μ, q⟩, ⟨hμ, hq⟩, rfl⟩; exact hmaps μ (hSsub hμ) q (hKsub hq))
  exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => (hG μ hμ).2.2 r (h2ContactTransPhase (b μ) q) ⟨(μ, q), ⟨hμ, hq⟩, rfl⟩⟩⟩



/-! ### Section 3: Tube Conversions, Transport-at-0, Joint Action Holomorphy, Reverse-Evol Zero, and Tangent Cone Flow -/

private lemma h4b2b_h2ConicTube_eq_g1Tube {r : ℝ} (hr : 0 < r) :
    h2ConicTube 0 r = g1Tube (Metric.ball (0 : H3ModQ) r) r r := by
  ext pt
  simp only [h2ConicTube, g1Tube, f1ConicSector, g1BaseQ, Set.mem_ofPred_eq, Metric.mem_ball,
    dist_zero_right, sub_zero]
  constructor
  · rintro ⟨hp0, hnorm⟩
    have h1 : ‖(p9ToH2Pt (f1PhaseToContact pt)).1‖ < r :=
      lt_of_le_of_lt (norm_fst_le _) hnorm
    have h2 : ‖(p9ToH2Pt (f1PhaseToContact pt)).2.1‖ < r :=
      lt_of_le_of_lt ((norm_fst_le _).trans (norm_snd_le _)) hnorm
    have h3 : ‖(p9ToH2Pt (f1PhaseToContact pt)).2.2‖ < r :=
      lt_of_le_of_lt ((norm_snd_le _).trans (norm_snd_le _)) hnorm
    have h3i := (pi_norm_lt_iff hr).mp h3
    refine ⟨hp0, h2, h1, h3i 0, h3i 1⟩
  · rintro ⟨hp0, hq, hz, ht0, ht1⟩
    refine ⟨hp0, ?_⟩
    rw [Prod.norm_def, Prod.norm_def]
    refine max_lt hz (max_lt hq ?_)
    rw [pi_norm_lt_iff hr]
    intro i; fin_cases i <;> assumption

private lemma h4b2b_isOpen_g1Tube {V : Set G1Q} {rZ rTh : ℝ} (hOV : IsOpen V) :
    IsOpen (g1Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} :=
    hOV.preimage (continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
      · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply (0 : Fin 3)).comp continuous_fst).norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    refine isOpen_iff_mem_nhds.mpr fun pt hpt => ?_
    have hc1 : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) pt :=
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    have hc2 : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) pt :=
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    filter_upwards [h1.mem_nhds hpt.1, hc1.preimage_mem_nhds (Iio_mem_nhds hpt.2.1),
      hc2.preimage_mem_nhds (Iio_mem_nhds hpt.2.2)] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have heq : g1Tube V rZ rTh = {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} ∩
      {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    ext pt; simp [g1Tube]; tauto
  rw [heq]; exact (h2.inter h3).inter h4

private lemma h4b2b_isConic_g1Tube (V : Set G1Q) (rZ rTh : ℝ) :
    f1IsConic (g1Tube V rZ rTh) := fun pt hpt c hc =>
  ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.2⟩

private lemma h4b2b_f1ZIsAnalytic_of_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) :=
  ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
    fun r => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w))
        ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id),
      (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKs => by
      obtain ⟨M, A, hM, hA0, hG⟩ := hP.2 {μ} K isCompact_singleton
        (Set.singleton_subset_iff.mpr hμ) hK hKs
      exact ⟨M, A, hM, hA0, (hG μ rfl).2.2⟩⟩

private lemma h4b2b_f4NormalTransportZ_at_zero
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {D_t : Set ℂ} {U_src U_big : Set F1PhasePt}
    {H : ℂ → F1PhasePt → ℂ} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt} {B : ℂ → F1ZSym}
    (hFlow : f4IsClassicalTubeFlow D_t (Set.univ : Set ℂ) U_src ∅ U_big
      (fun t _ => H t) (fun t _ => Φ t) (fun t _ => Ψ t))
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U_src P) :
    f1ZEqOn (U_big ∩ U_src) (f4NormalTransportZ B Φ Ψ m P 0) P := by
  set BW : ℂ → F1DropSym := fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))
  set PW : F1DropSym := f1NormalToWeyl (f1ToDrop m P)
  have hPre : ∀ (r k : ℕ) (z : F1PhasePt),
      f4WeylInteractPrefix BW Φ Ψ PW r 0 k z.1 z.2 = if k ≤ r then PW k z.1 z.2 else 0 := by
    intro r
    induction r with
    | zero =>
        intro k z
        simp only [f4WeylInteractPrefix]
        split_ifs with h1 h2
        · subst h1; rfl
        · omega
        · omega
        · rfl
    | succ r ih =>
        intro k z
        simp only [f4WeylInteractPrefix]
        by_cases hk : k ≤ r
        · have hk' : k ≤ r + 1 := by omega
          simp only [hk, hk', ↓reduceIte, ih k z]
        · by_cases hk1 : k = r + 1
          · subst hk1
            simp only [show ¬ (r + 1 ≤ r) by omega, ↓reduceIte, le_refl, zero_mul,
              intervalIntegral.integral_zero, add_zero]
          · simp only [hk, hk1, show ¬ (k ≤ r + 1) by omega, ↓reduceIte]
  have hPhi0 : ∀ q ∈ U_big, Φ 0 q = q := fun q hq =>
    hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 trivial q hq
  have hTrans : ∀ r : ℕ, Set.EqOn (f1Piece (f4WeylTransport BW Φ Ψ PW 0) r)
      (f1Piece PW r) U_big := fun r q hq => by
    simp only [f1Piece, f4WeylTransport, f4WeylInteract]
    rw [hPhi0 q hq, hPre r r q]; simp
  have hU_open : IsOpen (U_big ∩ U_src) := hFlow.2.2.2.2.2.2.1.inter hFlow.2.2.1
  have hNorm := h4b2_f1DropWeylConv_congr hU_open (1 / 2 : ℂ)
    (fun r q hq => hTrans r hq.1)
  have hOne : f1DropIsAnalytic 0 U_src (f1ToDrop 0 f1ZOne) := by
    refine ⟨hP.2.1, hP.2.2.1, fun r => ?_, fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
    · cases r with
      | zero =>
          exact ⟨(analyticOnNhd_const (v := (1 : ℂ))).congr hP.2.1
              (fun _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]),
            fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
      | succ r =>
          exact ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hP.2.1
              (fun _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]),
            fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
    · cases r with
      | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      | succ r =>
          have h0 : f1ToDrop 0 f1ZOne (r + 1) q.1 q.2 = 0 := by simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
          rw [h0, norm_zero]; positivity
  have hWeylInv := (hF1.2.2.1 U_src m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) hP.2 hOne).2.2.2.2.2.2.1
  intro d q hq
  simp only [f4NormalTransportZ, f4NormalTransportDrop, f1OfDrop, f1WeylToNormal]
  split_ifs with hle
  · have h1 := hNorm (m - d).toNat hq
    have h2 : f1DropWeylConv (1 / 2) PW (m - d).toNat q.1 q.2 =
        f1ToDrop m P (m - d).toNat q.1 q.2 := hWeylInv (m - d).toNat q hq.2
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    exact h1.trans (h2.trans (by simp only [f1ToDrop]; rw [hsub]))
  · exact (hP.1 d (by omega) q hq.2).symm

private lemma h4b2b_sheafLocal_of_contactTrans (hH2 : T_h_2_contact_factor_v1) (a : H2ContactPt) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h2ContactTransOpLift a) (h2ContactTransPhase a) := by
  intro V1 V2 h1o h1c h1s h2o h2c _ hM
  have hm := ((hH2.1 a).2.2.2.2.2 V1 h1o h1c h1s).2.2.2.1
  exact ⟨fun P Q hPQ d q hq => hm.1 P Q hPQ d q (hM hq),
    fun d q hq => hm.2.1 d q (hM hq),
    fun P Q d q hq => hm.2.2.1 P Q d q (hM hq),
    fun c P d q hq => hm.2.2.2.1 c P d q (hM hq),
    fun m P hP => let ha := (hm.2.2.2.2.1 m P hP).1
      ⟨⟨fun d hd q hq => ha.1 d hd q (hM hq), h2o, h2c,
        fun r => ⟨fun q hq => (ha.2.2.2.1 r).1 q (hM hq),
          fun q hq c hc => (ha.2.2.2.1 r).2 q (hM hq) c hc⟩,
        fun K hK hKs => ha.2.2.2.2 K hK (hKs.trans hM)⟩,
       fun q hq => (hm.2.2.2.2.1 m P hP).2 q (hM hq)⟩,
    fun m n P Q hP hQ d q hq => hm.2.2.2.2.2.1 m n P Q hP hQ d q (hM hq),
    fun m P hP d q hq => hm.2.2.2.2.2.2 m P hP d q (hM hq)⟩

private lemma h4b2b_linPhase_ana {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω' : Set E} {M Minv : E → Matrix (Fin 3) (Fin 3) ℂ}
    (hOΩ' : IsOpen Ω')
    (hM_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => M μ i j) Ω')
    (hMinv_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => Minv μ i j) Ω')
    (hMinv_eq : ∀ μ ∈ Ω', (M μ)⁻¹ = Minv μ) :
    AnalyticOnNhd ℂ (fun p : E × F1PhasePt => h4LinearBasePhase (M p.1) p.2) (Ω' ×ˢ Set.univ) := by
  intro p hp
  have h1 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E × F1PhasePt => ((M z.1).mulVec z.2.1) i) p := fun i => by
    have hfun : (fun z : E × F1PhasePt => ((M z.1).mulVec z.2.1) i) =
        fun z => ∑ j : Fin 3, M z.1 i j * z.2.1 j := by
      funext z; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine h2_analyticAt_sum _ _ _ fun j _ => ?_
    exact ((hM_ana i j p.1 hp.1).comp analyticAt_fst).mul
      (((ContinuousLinearMap.proj (R := ℂ) j).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E F1PhasePt))).analyticAt p)
  have h2 : ∀ i : Fin 3, AnalyticAt ℂ (fun z : E × F1PhasePt => ((M z.1)⁻¹.transpose.mulVec z.2.2) i) p := fun i => by
    have hsum : AnalyticAt ℂ (fun z : E × F1PhasePt => ∑ j : Fin 3, Minv z.1 j i * z.2.2 j) p :=
      h2_analyticAt_sum _ _ _ fun j _ => ((hMinv_ana j i p.1 hp.1).comp analyticAt_fst).mul
        (((ContinuousLinearMap.proj (R := ℂ) j).comp
          ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ E F1PhasePt))).analyticAt p)
    have hev : (fun z : E × F1PhasePt => ∑ j : Fin 3, Minv z.1 j i * z.2.2 j) =ᶠ[𝓝 p]
        fun z => ((M z.1)⁻¹.transpose.mulVec z.2.2) i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω' ×ˢ Set.univ, (hOΩ'.prod isOpen_univ).mem_nhds hp,
        fun z hz => by simp [hMinv_eq z.1 hz.1, Matrix.mulVec, dotProduct]⟩
    exact hsum.congr hev
  have h1vec : AnalyticAt ℂ (fun z : E × F1PhasePt => (M z.1).mulVec z.2.1) p :=
    (h2_analyticAt_fin3 (h1 0) (h1 1) (h1 2)).congr
      (Filter.EventuallyEq.of_eq (funext fun z => funext fun i => by fin_cases i <;> rfl))
  have h2vec : AnalyticAt ℂ (fun z : E × F1PhasePt => (M z.1)⁻¹.transpose.mulVec z.2.2) p :=
    (h2_analyticAt_fin3 (h2 0) (h2 1) (h2 2)).congr
      (Filter.EventuallyEq.of_eq (funext fun z => funext fun i => by fin_cases i <;> rfl))
  exact h2_analyticAt_prod h1vec h2vec

private lemma h4b2b_linOp_fam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω' : Set E} {U_in U_out : Set F1PhasePt} {m : ℤ}
    {M Minv : E → Matrix (Fin 3) (Fin 3) ℂ} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω')
    (hM_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => M μ i j) Ω')
    (hMinv_ana : ∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => Minv μ i j) Ω')
    (hMinv_eq : ∀ μ ∈ Ω', (M μ)⁻¹ = Minv μ)
    (hOout : IsOpen U_out) (hCout : f1IsConic U_out)
    (hmaps : ∀ μ ∈ Ω', ∀ q ∈ U_out, h4LinearBasePhase (M μ) q ∈ U_in)
    (hP : h2FamilyIsAnalytic m Ω' U_in P) :
    h2FamilyIsAnalytic m Ω' U_out (fun μ => h4LinearBaseOp (M μ) (P μ)) := by
  have hphase_ana := h4b2b_linPhase_ana hOΩ' hM_ana hMinv_ana hMinv_eq
  refine ⟨⟨hOΩ', hOout, hCout, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hmaps μ hμ q hq),
    fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : E × F1PhasePt => (z.1, h4LinearBasePhase (M z.1) z.2))
        ((hP.1.2.2.2.2 r).1 (p.1, h4LinearBasePhase (M p.1) p.2) ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)
        (h2_analyticAt_prod analyticAt_fst (hphase_ana p ⟨hp.1, trivial⟩)),
      fun μ hμ q hq c hc => by
        have hscale : h4LinearBasePhase (M μ) (q.1, c • q.2) =
            ((h4LinearBasePhase (M μ) q).1, c • (h4LinearBasePhase (M μ) q).2) := by
          simp [h4LinearBasePhase, Matrix.mulVec_smul]
        simp only [f1ZPiece, h4LinearBaseOp]
        change P μ (m - r) (h4LinearBasePhase (M μ) (q.1, c • q.2)).1 (h4LinearBasePhase (M μ) (q.1, c • q.2)).2 = _
        rw [hscale]
        exact (hP.1.2.2.2.2 r).2 μ hμ _ (hmaps μ hμ q hq) c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  let K' : Set F1PhasePt := (fun p : E × F1PhasePt => h4LinearBasePhase (M p.1) p.2) '' (S ×ˢ K)
  obtain ⟨M0, A0, hM0, hA0, hG⟩ := hP.2 S K' hS hSsub
    ((hS.prod hK).image_of_continuousOn
      (hphase_ana.continuousOn.mono (Set.prod_mono hSsub (Set.subset_univ _))))
    (by rintro _ ⟨⟨μ, q⟩, ⟨hμ, hq⟩, rfl⟩; exact hmaps μ (hSsub hμ) q (hKsub hq))
  exact ⟨M0, A0, hM0, hA0, fun μ hμ =>
    ⟨hM0, hA0, fun r q hq => (hG μ hμ).2.2 r (h4LinearBasePhase (M μ) q) ⟨(μ, q), ⟨hμ, hq⟩, rfl⟩⟩⟩

private lemma h4b2b_joint_iter_dir_gen {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Ω : Set P} {U : Set X} (hOΩ : IsOpen Ω) (hOU : IsOpen U) (v : X) (n : ℕ) :
    ∀ {f : P → X → ℂ},
      AnalyticOnNhd ℂ (fun x : P × X => f x.1 x.2) (Ω ×ˢ U) →
      AnalyticOnNhd ℂ (fun x : P × X =>
        ((fun g y => fderiv ℂ g y v)^[n] (f x.1)) x.2) (Ω ×ˢ U) := by
  induction n with
  | zero => intro f hf; exact hf
  | succ n ih =>
    intro f hf; have hG := ih hf
    let G : P × X → ℂ := fun x => ((fun g y => fderiv ℂ g y v)^[n] (f x.1)) x.2
    intro x hx
    have hev : (fun z : P × X => ((fun g y => fderiv ℂ g y v)^[n + 1] (f z.1)) z.2) =ᶠ[𝓝 x]
        fun z => fderiv ℂ G z (0, v) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hOΩ.prod hOU).mem_nhds hx, fun z hz => by
        dsimp only; rw [Function.iterate_succ_apply']
        exact h2_fderiv_mk_right (hG z hz).differentiableAt v⟩
    exact (DirectionalDerivatives.analyticAt_directional (hG x hx) (0, v)).congr hev.symm

/-- Joint piece holomorphy of `f1ZProd m n (A μ) (B μ)` on `Ω ×ˢ U`. -/
private lemma h4b2b_joint_f1ZProd_ana {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {m n : ℤ} {A B : E → F1ZSym}
    (hOΩ : IsOpen Ω) (hOU : IsOpen U)
    (hA_ana : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => A x.1 (m - (l : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U))
    (hB_ana : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => B x.1 (n - (l : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U)) :
    ∀ k : ℕ, AnalyticOnNhd ℂ
      (fun x : E × F1PhasePt => f1ZProd m n (A x.1) (B x.1) (m + n - (k : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U) := by
  intro k
  have hIterP : ∀ (r : ℕ) (α : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP α (f1Piece (f1ToDrop m (A x.1)) r) x.2) (Ω ×ˢ U) := by
    intro r α
    have h0 := h4b2b_joint_iter_dir_gen hOΩ hOU ((0 : F1Coord), Pi.single 0 1) (α 0)
      (f := fun μ pt => A μ (m - (r : ℤ)) pt.1 pt.2) (hA_ana r)
    have h1 := h4b2b_joint_iter_dir_gen hOΩ hOU ((0 : F1Coord), Pi.single 1 1) (α 1)
      (f := fun μ => (f1DP 0)^[α 0] (fun pt => A μ (m - (r : ℤ)) pt.1 pt.2)) h0
    exact h4b2b_joint_iter_dir_gen hOΩ hOU ((0 : F1Coord), Pi.single 2 1) (α 2)
      (f := fun μ => (f1DP 1)^[α 1] ((f1DP 0)^[α 0] (fun pt => A μ (m - (r : ℤ)) pt.1 pt.2))) h1
  have hIterY : ∀ (s : ℕ) (α : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (f1Piece (f1ToDrop n (B x.1)) s) x.2) (Ω ×ˢ U) := by
    intro s α
    have h0 := h4b2b_joint_iter_dir_gen hOΩ hOU (Pi.single 0 1, (0 : F1Coord)) (α 0)
      (f := fun μ pt => B μ (n - (s : ℤ)) pt.1 pt.2) (hB_ana s)
    have h1 := h4b2b_joint_iter_dir_gen hOΩ hOU (Pi.single 1 1, (0 : F1Coord)) (α 1)
      (f := fun μ => (f1DY 0)^[α 0] (fun pt => B μ (n - (s : ℤ)) pt.1 pt.2)) h0
    exact h4b2b_joint_iter_dir_gen hOΩ hOU (Pi.single 2 1, (0 : F1Coord)) (α 2)
      (f := fun μ => (f1DY 1)^[α 1] ((f1DY 0)^[α 0] (fun pt => B μ (n - (s : ℤ)) pt.1 pt.2))) h1
  intro x hx
  have hfun : (fun z : E × F1PhasePt => f1ZProd m n (A z.1) (B z.1) (m + n - (k : ℤ)) z.2.1 z.2.2) =
      fun z => f1DropProd (f1ToDrop m (A z.1)) (f1ToDrop n (B z.1)) k z.2.1 z.2.2 := by
    funext z
    simp only [f1ZProd, f1OfDrop, show m + n - (k : ℤ) ≤ m + n by omega, ↓reduceIte,
      show (m + n - (m + n - (k : ℤ))).toNat = k by omega]
  rw [hfun]
  refine h2_analyticAt_sum _ _ _ fun r _ => h2_analyticAt_sum _ _ _ fun s _ =>
    h2_analyticAt_sum _ _ _ fun a0 _ => h2_analyticAt_sum _ _ _ fun a1 _ => ?_
  exact (analyticAt_const.mul (hIterP r ![a0, a1, k - r - s - a0 - a1] x hx)).mul
    (hIterY s ![a0, a1, k - r - s - a0 - a1] x hx)

/-- Joint holomorphy of `g1Act m (P μ) (f μ)` in `(μ, q, t)` whenever `P` is jointly analytic on
`Ω ×ˢ g1Tube V rZ rTh` and `f` is jointly analytic on `Ω ×ˢ g1ConeDom V`. -/
private lemma h4b2b_joint_g1Act_ana
    (hG1 : T_g_1_local_model_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set G1Q} {rZ rTh : ℝ} {m : ℤ}
    {P : E → F1ZSym} {f : E → G1ModForm}
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hP_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : E × F1PhasePt => P x.1 (m - (l : ℤ)) x.2.1 x.2.2) (Ω ×ˢ g1Tube V rZ rTh))
    (hf_ana : ∀ r0 : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => f x.1 r0 x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V)) :
    ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => g1Act m (P x.1) (f x.1) r x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V) := by
  have hOU : IsOpen (g1Tube V rZ rTh) := h4b2b_isOpen_g1Tube hOV
  have hOW : IsOpen (g1ConeDom V) :=
    (hOV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hTaylor_ana : ∀ (l h : ℕ) (β : Fin 2 → ℕ),
      AnalyticOnNhd ℂ (fun x : E × G1ModPt => g1SymTaylorCoeff m (P x.1) l h β x.2.1)
        (Ω ×ˢ g1ConeDom V) := by
    intro l h β
    have h1 := h4b2b_joint_iter_dir_gen hOΩ hOU ((0 : F1Coord), Pi.single 2 1) (β 1)
      (f := fun μ pt => P μ (m - (l : ℤ)) pt.1 pt.2) (hP_ana l)
    have h2 := h4b2b_joint_iter_dir_gen hOΩ hOU ((0 : F1Coord), Pi.single 1 1) (β 0)
      (f := fun μ => (f1DP 2)^[β 1] (fun pt => P μ (m - (l : ℤ)) pt.1 pt.2)) h1
    have h3 := h4b2b_joint_iter_dir_gen hOΩ hOU (Pi.single 0 1, (0 : F1Coord)) h
      (f := fun μ => (f1DP 1)^[β 0] ((f1DP 2)^[β 1] (fun pt => P μ (m - (l : ℤ)) pt.1 pt.2))) h2
    intro x hx
    have hLift : AnalyticAt ℂ (fun z : E × G1ModPt => (z.1, ((![0, z.2.1 0, z.2.1 1], ![1, 0, 0]) : F1PhasePt))) x :=
      h2_analyticAt_prod analyticAt_fst
        (h2_analyticAt_prod
          (h2_analyticAt_fin3 analyticAt_const
            (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
              ((ContinuousLinearMap.fst ℂ G1Q ℂ).comp (ContinuousLinearMap.snd ℂ E G1ModPt))).analyticAt x)
            (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
              ((ContinuousLinearMap.fst ℂ G1Q ℂ).comp (ContinuousLinearMap.snd ℂ E G1ModPt))).analyticAt x))
          analyticAt_const)
    have hmem : (x.1, ((![0, x.2.1 0, x.2.1 1], ![1, 0, 0]) : F1PhasePt)) ∈ Ω ×ˢ g1Tube V rZ rTh :=
      ⟨hx.1, one_ne_zero, by
        simpa [g1BaseQ, show (![x.2.1 0, x.2.1 1] : G1Q) = x.2.1 from funext fun i => by fin_cases i <;> rfl] using hx.2.1,
        by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
    exact analyticAt_const.mul (AnalyticAt.comp
      (f := fun z : E × G1ModPt => (z.1, ((![0, z.2.1 0, z.2.1 1], ![1, 0, 0]) : F1PhasePt)))
      (h3 _ hmem) hLift)
  have hModIter_ana : ∀ (r0 : ℕ) (β : Fin 2 → ℕ) (a : ℕ),
      AnalyticOnNhd ℂ (fun x : E × G1ModPt =>
        g1ModIterT a (g1ModIterQ β (g1ModPiece (f x.1) r0)) x.2) (Ω ×ˢ g1ConeDom V) := by
    intro r0 β a
    have hq0 := h4b2b_joint_iter_dir_gen hOΩ hOW (Pi.single 0 1, (0 : ℂ)) (β 0)
      (f := fun μ qt => f μ r0 qt.1 qt.2) (hf_ana r0)
    have hq1 := h4b2b_joint_iter_dir_gen hOΩ hOW (Pi.single 1 1, (0 : ℂ)) (β 1)
      (f := fun μ => (g1ModDq 0)^[β 0] (fun qt => f μ r0 qt.1 qt.2)) hq0
    exact h4b2b_joint_iter_dir_gen hOΩ hOW ((0 : G1Q), (1 : ℂ)) a
      (f := fun μ => (g1ModDq 1)^[β 1] ((g1ModDq 0)^[β 0] (fun qt => f μ r0 qt.1 qt.2))) hq1
  intro r x hx
  refine h2_analyticAt_sum _ _ _ fun r0 _ => h2_analyticAt_sum _ _ _ fun l _ =>
    h2_analyticAt_sum _ _ _ fun h _ => h2_analyticAt_sum _ _ _ fun b0 _ => ?_
  set b1 : ℕ := r - r0 - l - h - b0
  set β : Fin 2 → ℕ := ![b0, b1]
  set s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
  have hWeyl_eq : (fun z : E × G1ModPt =>
      (g1WeylZ^[h] (fun qt => qt.2 ^ s * g1ModIterQ β (g1ModPiece (f z.1) r0) qt)) z.2) =ᶠ[𝓝 x]
      fun z => (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
        (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          z.2.2 ^ (s - (h : ℤ) + (a : ℤ)) *
          g1ModIterT a (g1ModIterQ β (g1ModPiece (f z.1) r0)) z.2 := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ g1ConeDom V, (hOΩ.prod hOW).mem_nhds hx, fun z hz => ?_⟩
    have hf_z : AnalyticOnNhd ℂ (g1ModIterQ β (g1ModPiece (f z.1) r0)) (g1ConeDom V) := fun qt hqt =>
      AnalyticAt.comp (f := fun w : G1ModPt => (z.1, w))
        (hModIter_ana r0 β 0 (z.1, qt) ⟨hz.1, hqt⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id)
    exact hG1.2.1.2.2.2.2 (g1ConeDom V) (g1ModIterQ β (g1ModPiece (f z.1) r0)) h s hOW
      (fun _ hqt => hqt.2) hf_z z.2 hz.2
  have hRHS_ana : AnalyticAt ℂ (fun z : E × G1ModPt =>
      (-1 : ℂ) ^ h * ∑ a ∈ Finset.range (h + 1),
        (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
          z.2.2 ^ (s - (h : ℤ) + (a : ℤ)) *
          g1ModIterT a (g1ModIterQ β (g1ModPiece (f z.1) r0)) z.2) x := by
    refine analyticAt_const.mul (h2_analyticAt_sum _ _ _ fun a _ => ?_)
    have ht_ana : AnalyticAt ℂ (fun z : E × G1ModPt => z.2.2) x :=
      ((ContinuousLinearMap.snd ℂ G1Q ℂ).comp (ContinuousLinearMap.snd ℂ E G1ModPt)).analyticAt x
    have hzpow : AnalyticAt ℂ (fun z : E × G1ModPt => z.2.2 ^ (s - (h : ℤ) + (a : ℤ))) x :=
      ht_ana.zpow hx.2.2
    exact (analyticAt_const.mul hzpow).mul (hModIter_ana r0 β a x hx)
  exact (hTaylor_ana l h β x hx).mul (hRHS_ana.congr hWeyl_eq.symm)

/-- Zero-domain-loss vanishing of `g2TangentEvolInv ... 1 n` on `g1ConeDom V_0` whenever `n`
vanishes on `g1ConeDom V_1`. -/
private lemma h4b2b_g2TangentEvolInv_zero_of_eq_zero
    {V0 V1 V2 V3 : Set G1Q} {B : ℂ → F1ZSym}
    {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ} {n : G1ModForm}
    (hOV1 : IsOpen V1) (hOV2 : IsOpen V2) (hOV3 : IsOpen V3)
    (hχ_cont : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (χ (1 - (s : ℂ))) V3)
    (hχInv1_cont : ContinuousOn (χInv 1) V2)
    (hlam_cont : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (lam (1 - (s : ℂ))) V3)
    (hlam1_cont : ContinuousOn (lam 1) V1)
    (hχ0 : ∀ q ∈ V0, χ 0 q = q)
    (hM01 : ∀ q ∈ V0, χInv 1 q ∈ V1)
    (hM12 : ∀ q ∈ V1, χ 1 q ∈ V2)
    (hM23 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ V2, χInv (1 - (s : ℂ)) q ∈ V3)
    (hInv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ V2,
      χ (1 - (s : ℂ)) (χInv (1 - (s : ℂ)) q) = q)
    (hInv1 : ∀ q ∈ V1, χInv 1 (χ 1 q) = q)
    (hlam_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ V3, lam (1 - (s : ℂ)) q ≠ 0)
    (hlam1_ne : ∀ q ∈ V1, lam 1 q ≠ 0)
    (hlam0_ne : ∀ q ∈ V0, lam 0 q ≠ 0)
    (hn0 : g1ModEqOn (g1ConeDom V1) n g1ModZero) :
    g1ModEqOn (g1ConeDom V0) (g2TangentEvolInv B χ χInv lam J 1 n) g1ModZero := by
  have hIter_ev0 : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (v : X) (k : ℕ) {g : X → ℂ} {x : X},
      g =ᶠ[𝓝 x] 0 → ((fun h y => fderiv ℂ h y v)^[k] g) =ᶠ[𝓝 x] 0 := by
    intro X _ _ v k
    induction k with
    | zero => intro g x hg; exact hg
    | succ k ih =>
      intro g x hg
      have h1 : ((fun h y => fderiv ℂ h y v)^[k] g) =ᶠ[𝓝 x] 0 := ih hg
      obtain ⟨t, ht, h⟩ := eventually_iff_exists_mem.mp h1
      obtain ⟨S, hSt, hSo, hxS⟩ := mem_nhds_iff.mp ht
      refine eventually_iff_exists_mem.mpr ⟨S, hSo.mem_nhds hxS, fun y hy => ?_⟩
      rw [Function.iterate_succ_apply']
      have hev_y : ((fun h z => fderiv ℂ h z v)^[k] g) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
        eventually_iff_exists_mem.mpr ⟨S, hSo.mem_nhds hy, fun z hz => h z (hSt hz)⟩
      rw [hev_y.fderiv_eq, fderiv_const_apply]; rfl
  have hWeyl_ev0 : ∀ (h : ℕ) (s : ℤ) {g : G1ModPt → ℂ} {x : G1ModPt},
      g =ᶠ[𝓝 x] 0 → (g1WeylZ^[h] (fun qt => qt.2 ^ s * g qt)) x = 0 := by
    intro h s
    have hstep : ∀ (k : ℕ) {f : G1ModPt → ℂ} {x : G1ModPt}, f =ᶠ[𝓝 x] 0 → (g1WeylZ^[k] f) =ᶠ[𝓝 x] 0 := by
      intro k
      induction k with
      | zero => intro f x hf; exact hf
      | succ k ih =>
        intro f x hf
        obtain ⟨t, ht, h⟩ := eventually_iff_exists_mem.mp (ih hf)
        obtain ⟨S, hSt, hSo, hxS⟩ := mem_nhds_iff.mp ht
        refine eventually_iff_exists_mem.mpr ⟨S, hSo.mem_nhds hxS, fun y hy => ?_⟩
        rw [Function.iterate_succ_apply']
        have hev_y : (g1WeylZ^[k] f) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
          eventually_iff_exists_mem.mpr ⟨S, hSo.mem_nhds hy, fun z hz => h z (hSt hz)⟩
        simp [g1WeylZ, g1ModDt, hev_y.fderiv_eq, h y (hSt hy)]
    intro g x hg
    have hm : (fun qt : G1ModPt => qt.2 ^ s * g qt) =ᶠ[𝓝 x] 0 :=
      hg.mono fun qt hqt => by simp [hqt]
    exact (hstep h hm).eq_of_nhds
  have hPre : ∀ (r k : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ qt ∈ g1ConeDom V1,
      g2InteractionPrefix (g2RevOp B 1) (g2RevChi χ χInv 1) (g2RevChiInv χ χInv 1)
        (g2RevLam χ χInv lam 1) (g2RevJ χ χInv J 1) n r k (s : ℂ) qt = 0 := by
    intro r
    induction r with
    | zero =>
      intro k s _ qt hqt
      simp only [g2InteractionPrefix]
      split_ifs with hk
      · exact hn0 0 qt hqt
      · rfl
    | succ r ih =>
      intro k s hs qt hqt
      simp only [g2InteractionPrefix]
      by_cases hk : k ≤ r
      · simp only [hk, ↓reduceIte]; exact ih k s hs qt hqt
      · by_cases hk1 : k = r + 1
        · subst hk1
          simp only [hk, ↓reduceIte, hn0 (r + 1) qt hqt, g1ModZero, zero_add]
          have hInt0 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
              (s : ℂ) * ∑ d ∈ Finset.range (r + 1),
                g2HalfFormPullInv (g2RevChiInv χ χInv 1 ((u : ℂ) * (s : ℂ)))
                  (g2RevLam χ χInv lam 1 ((u : ℂ) * (s : ℂ)))
                  (g2RevJ χ χInv J 1 ((u : ℂ) * (s : ℂ)))
                  (g2HigherDropOp (g2RevOp B 1 ((u : ℂ) * (s : ℂ))) (d + 1)
                    (g2HalfFormPull (g2RevChi χ χInv 1 ((u : ℂ) * (s : ℂ)))
                      (g2RevLam χ χInv lam 1 ((u : ℂ) * (s : ℂ)))
                      (g2RevJ χ χInv J 1 ((u : ℂ) * (s : ℂ)))
                      (g2InteractionPrefix (g2RevOp B 1) (g2RevChi χ χInv 1) (g2RevChiInv χ χInv 1)
                        (g2RevLam χ χInv lam 1) (g2RevJ χ χInv J 1) n r (r - d) ((u : ℂ) * (s : ℂ))))) qt = 0 := by
            intro u hu
            have hus : u * s ∈ Set.Icc (0 : ℝ) 1 := by
              rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
              exact ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_left hs.1 hu.2).trans hs.2⟩
            have hcast : ((u : ℂ) * (s : ℂ)) = ((u * s : ℝ) : ℂ) := by push_cast; rfl
            rw [hcast]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
            simp only [g2HalfFormPullInv]
            refine mul_eq_zero_of_right _ ?_
            set q'' := g2RevChiInv χ χInv 1 ((u * s : ℝ) : ℂ) qt.1
            set t'' := (g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ) q'')⁻¹ * qt.2
            have hq1 : χ 1 qt.1 ∈ V2 := hM12 qt.1 hqt.1
            have hq''_mem : q'' ∈ V3 := hM23 (u * s) hus (χ 1 qt.1) hq1
            have hχ_q'' : χ (1 - ((u * s : ℝ) : ℂ)) q'' = χ 1 qt.1 := hInv (u * s) hus (χ 1 qt.1) hq1
            have hrev_q'' : g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ) q'' = qt.1 := by
              simp only [g2RevChi, hχ_q'']; exact hInv1 qt.1 hqt.1
            have hrev_cont : ContinuousAt (g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ)) q'' := by
              have hc1 : ContinuousAt (χ (1 - ((u * s : ℝ) : ℂ))) q'' :=
                (hχ_cont (u * s) hus).continuousAt (hOV3.mem_nhds hq''_mem)
              have hc2 : ContinuousAt (χInv 1) (χ (1 - ((u * s : ℝ) : ℂ)) q'') := by
                rw [hχ_q'']; exact hχInv1_cont.continuousAt (hOV2.mem_nhds hq1)
              exact hc2.comp hc1
            have hlam_rev_ne : g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ) q'' ≠ 0 := by
              simp only [g2RevLam]
              refine mul_ne_zero (inv_ne_zero ?_) (hlam_ne (u * s) hus q'' hq''_mem)
              rw [hχ_q'', hInv1 qt.1 hqt.1]; exact hlam1_ne qt.1 hqt.1
            have hlam_rev_cont : ContinuousAt (g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ)) q'' := by
              have hc1 : ContinuousAt (lam (1 - ((u * s : ℝ) : ℂ))) q'' :=
                (hlam_cont (u * s) hus).continuousAt (hOV3.mem_nhds hq''_mem)
              have hc2 : ContinuousAt (fun x => lam 1 (g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ) x)) q'' :=
                (hlam1_cont.continuousAt (by rw [hrev_q'']; exact hOV1.mem_nhds hqt.1)).comp hrev_cont
              exact (hc2.inv₀ (by rw [hrev_q'']; exact hlam1_ne qt.1 hqt.1)).mul hc1
            have ht''_ne : t'' ≠ 0 := mul_ne_zero (inv_ne_zero hlam_rev_ne) hqt.2
            have hev_pull : g2HalfFormPull (g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ))
                (g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ))
                (g2RevJ χ χInv J 1 ((u * s : ℝ) : ℂ))
                (g2InteractionPrefix (g2RevOp B 1) (g2RevChi χ χInv 1) (g2RevChiInv χ χInv 1)
                  (g2RevLam χ χInv lam 1) (g2RevJ χ χInv J 1) n r (r - d) ((u * s : ℝ) : ℂ)) =ᶠ[𝓝 (q'', t'')] 0 := by
              have h1 : (fun w : G1ModPt => g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ) w.1) ⁻¹' V1 ∈ 𝓝 (q'', t'') :=
                (ContinuousAt.comp (g := g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ)) (f := (Prod.fst : G1ModPt → G1Q))
                  hrev_cont continuousAt_fst).preimage_mem_nhds
                  (by show V1 ∈ 𝓝 (g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ) q''); rw [hrev_q'']; exact hOV1.mem_nhds hqt.1)
              have h2 : (fun w : G1ModPt => g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ) w.1 * w.2) ⁻¹' {c : ℂ | c ≠ 0} ∈ 𝓝 (q'', t'') :=
                ((ContinuousAt.comp (g := g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ)) (f := (Prod.fst : G1ModPt → G1Q))
                  hlam_rev_cont continuousAt_fst).mul continuousAt_snd).preimage_mem_nhds
                  (isOpen_ne.mem_nhds (mul_ne_zero hlam_rev_ne ht''_ne))
              filter_upwards [h1, h2] with w hw1 hw2
              simp only [g2HalfFormPull, Pi.zero_apply]
              rw [ih (r - d) (u * s) hus (g2RevChi χ χInv 1 ((u * s : ℝ) : ℂ) w.1,
                g2RevLam χ χInv lam 1 ((u * s : ℝ) : ℂ) w.1 * w.2) ⟨hw1, hw2⟩, mul_zero]
            refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
            refine mul_eq_zero_of_right _ ?_
            have hq0 := hIter_ev0 (Pi.single (0 : Fin 2) 1, (0 : ℂ)) b0 hev_pull
            have hq1' := hIter_ev0 (Pi.single (1 : Fin 2) 1, (0 : ℂ)) (d + 1 + 1 - l - h - b0) hq0
            exact hWeyl_ev0 h _ hq1'
          exact (intervalIntegral.integral_congr hInt0).trans intervalIntegral.integral_zero
        · simp only [hk, hk1, ↓reduceIte]
  intro r qt hqt
  simp only [g2TangentEvolInv, g2TangentEvol, g2HalfFormPull, g1ModPiece, g2InteractionEvol]
  have hmem1 : g2RevChi χ χInv 1 1 qt.1 ∈ V1 := by
    simp only [g2RevChi, sub_self, hχ0 qt.1 hqt.1]; exact hM01 qt.1 hqt.1
  have hlam_ne1 : g2RevLam χ χInv lam 1 1 qt.1 ≠ 0 := by
    simp only [g2RevLam, sub_self, hχ0 qt.1 hqt.1]
    exact mul_ne_zero (inv_ne_zero (hlam1_ne _ (hM01 qt.1 hqt.1))) (hlam0_ne qt.1 hqt.1)
  have h0 := hPre r r 1 ⟨by norm_num, le_rfl⟩
    (g2RevChi χ χInv 1 1 qt.1, g2RevLam χ χInv lam 1 1 qt.1 * qt.2) ⟨hmem1, mul_ne_zero hlam_ne1 hqt.2⟩
  simp only [Complex.ofReal_one] at h0
  change g2RevJ χ χInv J 1 1 qt.1 *
    g2InteractionPrefix (g2RevOp B 1) (g2RevChi χ χInv 1) (g2RevChiInv χ χInv 1)
      (g2RevLam χ χInv lam 1) (g2RevJ χ χInv J 1) n r r 1
      (g2RevChi χ χInv 1 1 qt.1, g2RevLam χ χInv lam 1 1 qt.1 * qt.2) = 0
  rw [h0, mul_zero]

/-- Convert a `Λ_0`-preserving holomorphic classical tube flow into a `g2IsTangentSkewOp`
family and a `g2IsTangentConeFlow` satisfying all three `T_g_2` ODEs (`χ`, `lam`, `J`). -/
private lemma h4b2b_contact_to_tangentConeFlow
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {r_src r_tgt r_big r0 r1 r2 : ℝ}
    {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt} {H : ℂ → E → F1PhasePt → ℂ}
    {χ χInv : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    (hr0 : 0 < r0) (hr01 : r0 ≤ r1) (hr12 : r1 ≤ r2) (hr2b : r2 ≤ r_big)
    (hFlow : f4IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt)
      (h2ConicTube 0 r_big) H Φ Ψ)
    (hH_def : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_big,
      H t μ q = ∑ i : Fin 3, (Φ t μ q).2 i * deriv (fun τ => (Φ τ μ q).1 i) t)
    (hB_fam : h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') (h2ConicTube 0 r_big)
      (fun x => f1OfDrop 1 (f1SkewLift (H x.1 x.2))))
    (hB_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_big,
      f1Principal 1 (f1OfDrop 1 (f1SkewLift (H t μ))) q = H t μ q)
    (hB_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω',
      f1ZEqOn (h2ConicTube 0 r_big)
        (f1ZAdjoint 1 (f1OfDrop 1 (f1SkewLift (H t μ))))
        (f1ZSmul (-1) (f1OfDrop 1 (f1SkewLift (H t μ)))))
    (hΦ_L0 : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_big, ∀ s : ℂ, s ≠ 0 →
      Φ t μ (![0, q 0, q 1], ![s, 0, 0]) = (![0, χ μ t q 0, χ μ t q 1], ![lam μ t q * s, 0, 0]))
    (hχ_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_big))
    (hχInv_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_big))
    (hlam_ana : AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_big))
    (hJ_ana : AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_big))
    (hMaps01 : ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r0,
      χ μ t q ∈ Metric.ball (0 : G1Q) r1 ∧ χInv μ t q ∈ Metric.ball (0 : G1Q) r1)
    (hMaps12 : ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r1,
      χ μ t q ∈ Metric.ball (0 : G1Q) r2 ∧ χInv μ t q ∈ Metric.ball (0 : G1Q) r2)
    (hMaps2b : ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r2,
      χ μ t q ∈ Metric.ball (0 : G1Q) r_big ∧ χInv μ t q ∈ Metric.ball (0 : G1Q) r_big ∧
      χInv μ t (χ μ t q) = q ∧ χ μ t (χInv μ t q) = q)
    (hDet : ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      lam μ t q ≠ 0 ∧ J μ t q ≠ 0 ∧ (J μ t q) ^ 2 = (g2JacQ (χ μ t) q).det)
    (hAt0 : ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      χ μ 0 q = q ∧ lam μ 0 q = 1 ∧ J μ 0 q = 1) :
    let B : E → ℂ → F1ZSym := fun μ t => f1OfDrop 1 (f1SkewLift (H t μ))
    (∀ μ ∈ Ω', ∀ t ∈ D_t, g2IsTangentSkewOp (g1Tube (Metric.ball (0 : G1Q) r_big) r_big r_big) (B μ t)) ∧
    (∀ μ ∈ Ω', g2IsTangentConeFlow D_t (Metric.ball (0 : G1Q) r0) (Metric.ball (0 : G1Q) r1)
      (Metric.ball (0 : G1Q) r2) (Metric.ball (0 : G1Q) r_big)
      (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) := by
  intro B
  have hrb_pos : 0 < r_big := lt_of_lt_of_le hr0 ((hr01.trans hr12).trans hr2b)
  have hTube_eq : h2ConicTube 0 r_big = g1Tube (Metric.ball (0 : G1Q) r_big) r_big r_big :=
    h4b2b_h2ConicTube_eq_g1Tube hrb_pos
  have hH_L0 : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ pt ∈ h2ConicTube 0 r_big ∩ g1Lambda0Set, H t μ pt = 0 := by
    intro t ht μ hμ pt ⟨hptU, hptL⟩
    have hq_mem : g1BaseQ pt ∈ Metric.ball (0 : G1Q) r_big := by
      rw [hTube_eq] at hptU; exact hptU.2.1
    have hpt_eq : pt = (![0, g1BaseQ pt 0, g1BaseQ pt 1], ![pt.2 0, 0, 0]) := by
      refine Prod.ext (funext fun i => by fin_cases i; exact hptL.1; rfl; rfl)
        (funext fun i => by fin_cases i; rfl; exact hptL.2.1; exact hptL.2.2.1)
    have hΦ_ev : ∀ τ ∈ D_t, Φ τ μ pt =
        (![0, χ μ τ (g1BaseQ pt) 0, χ μ τ (g1BaseQ pt) 1], ![lam μ τ (g1BaseQ pt) * pt.2 0, 0, 0]) :=
      fun τ hτ => by rw [hpt_eq]; exact hΦ_L0 τ hτ μ hμ _ hq_mem (pt.2 0) hptU.1
    have hd0 : deriv (fun τ => (Φ τ μ pt).1 0) t = 0 := by
      have hev : (fun τ => (Φ τ μ pt).1 0) =ᶠ[𝓝 t] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hFlow.1.1.mem_nhds ht, fun τ hτ => by
          dsimp only; rw [hΦ_ev τ hτ]; rfl⟩
      rw [hev.deriv_eq]; exact deriv_const t (0 : ℂ)
    rw [hH_def t ht μ hμ pt hptU, Fin.sum_univ_three, hd0, mul_zero, zero_add]
    rw [hΦ_ev t ht]; simp
  have hSkew : ∀ μ ∈ Ω', ∀ t ∈ D_t,
      g2IsTangentSkewOp (g1Tube (Metric.ball (0 : G1Q) r_big) r_big r_big) (B μ t) := by
    intro μ hμ t ht
    rw [← hTube_eq]
    refine ⟨h4b2b_f1ZIsAnalytic_of_family hB_fam (μ := (t, μ)) ⟨ht, hμ⟩, hB_skew t ht μ hμ,
      fun pt hpt => by rw [hB_prin t ht μ hμ pt hpt.1]; exact hH_L0 t ht μ hμ pt hpt⟩
  refine ⟨hSkew, fun μ hμ => ?_⟩
  have hU_open : IsOpen (h2ConicTube 0 r_big) := (h2_conicTube_basics 0 r_big).1
  have hPt_mem : ∀ q ∈ Metric.ball (0 : G1Q) r_big, ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ h2ConicTube 0 r_big :=
    fun q hq => by
      rw [hTube_eq]
      refine ⟨one_ne_zero, ?_, by simp [hrb_pos], by simp [hrb_pos], by simp [hrb_pos]⟩
      simpa [g1BaseQ, show (![q 0, q 1] : G1Q) = q from funext fun i => by fin_cases i <;> rfl] using hq
  have hB1_eq_H : ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      f1ZPiece (B μ t) 1 =ᶠ[𝓝 (![0, q 0, q 1], ![1, 0, 0])] H t μ := fun t ht q hq =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨h2ConicTube 0 r_big, hU_open.mem_nhds (hPt_mem q hq),
      fun w hw => hB_prin t ht μ hμ w hw⟩
  have hCoeffB_eq : ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      g2CoeffB (B μ t) q = f1DY 0 (H t μ) (![0, q 0, q 1], ![1, 0, 0]) := fun t ht q hq => by
    simp only [g2CoeffB, g1SymTaylorCoeff, Nat.cast_zero, sub_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, mul_one, inv_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.iterate_zero, Function.iterate_one, id_eq, f1DY]
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single 0 1, 0)) (hB1_eq_H t ht q hq).fderiv_eq
  have hCoeffV_eq : ∀ t ∈ D_t, ∀ (i : Fin 2), ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      g2CoeffV (B μ t) i q = f1DP i.succ (H t μ) (![0, q 0, q 1], ![1, 0, 0]) := fun t ht i q hq => by
    fin_cases i
    · change g2CoeffV (B μ t) 0 q = f1DP 1 (H t μ) (![0, q 0, q 1], ![1, 0, 0])
      have hEq : g2CoeffV (B μ t) 0 q = f1DP 1 (f1ZPiece (B μ t) 1) (![0, q 0, q 1], ![1, 0, 0]) := by
        simp [g2CoeffV, g1SymTaylorCoeff]
      rw [hEq]
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single 1 1)) (hB1_eq_H t ht q hq).fderiv_eq
    · change g2CoeffV (B μ t) 1 q = f1DP 2 (H t μ) (![0, q 0, q 1], ![1, 0, 0])
      have hEq : g2CoeffV (B μ t) 1 q = f1DP 2 (f1ZPiece (B μ t) 1) (![0, q 0, q 1], ![1, 0, 0]) := by
        simp [g2CoeffV, g1SymTaylorCoeff]
      rw [hEq]
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single 2 1)) (hB1_eq_H t ht q hq).fderiv_eq
  have hH_dL0 : ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      f1DY 1 (H t μ) (![0, q 0, q 1], ![1, 0, 0]) = 0 ∧
      f1DY 2 (H t μ) (![0, q 0, q 1], ![1, 0, 0]) = 0 ∧
      f1DP 0 (H t μ) (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
    intro t ht q hq
    set pt : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
    have hHa : DifferentiableAt ℂ (H t μ) pt :=
      (AnalyticAt.comp (f := fun w : F1PhasePt => (t, μ, w))
        (hFlow.2.2.2.2.2.2.2.2.2.1 (t, μ, pt) ⟨ht, hμ, hPt_mem q hq⟩)
        (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt
    have hvan : ∀ v : F1PhasePt, (∀ᶠ s : ℂ in 𝓝 (0 : ℂ), H t μ (pt + s • v) = 0) →
        fderiv ℂ (H t μ) pt v = 0 := fun v hv => by
      have hline : HasDerivAt (fun s : ℂ => pt + s • v) v 0 := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add pt
      have hHa' : HasFDerivAt (H t μ) (fderiv ℂ (H t μ) pt) (pt + (0 : ℂ) • v) := by
        simpa only [zero_smul, add_zero] using hHa.hasFDerivAt
      have hd1 : HasDerivAt (fun s : ℂ => H t μ (pt + s • v)) (fderiv ℂ (H t μ) pt v) 0 :=
        hHa'.comp_hasDerivAt 0 hline
      exact hd1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hv)
    refine ⟨hvan (Pi.single 1 1, 0) ?_, hvan (Pi.single 2 1, 0) ?_, hvan (0, Pi.single 0 1) ?_⟩
    · have hball : Metric.ball (0 : G1Q) r_big ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds hq
      have hcont : ContinuousAt (fun s : ℂ => q + s • (Pi.single (0 : Fin 2) 1 : G1Q)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hball)] with s hs
      set q' : G1Q := q + s • (Pi.single (0 : Fin 2) 1 : G1Q)
      have heq : pt + s • (Pi.single 1 1, (0 : F1Coord)) = (![0, q' 0, q' 1], ![1, 0, 0]) := by
        refine Prod.ext (funext fun i => by fin_cases i <;> simp [pt, q', Matrix.vecHead, Matrix.vecTail])
          (funext fun i => by fin_cases i <;> simp [pt])
      rw [heq]; exact hH_L0 t ht μ hμ _ ⟨hPt_mem q' hs, rfl, rfl, rfl, one_ne_zero⟩
    · have hball : Metric.ball (0 : G1Q) r_big ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds hq
      have hcont : ContinuousAt (fun s : ℂ => q + s • (Pi.single (1 : Fin 2) 1 : G1Q)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hball)] with s hs
      set q' : G1Q := q + s • (Pi.single (1 : Fin 2) 1 : G1Q)
      have heq : pt + s • (Pi.single 2 1, (0 : F1Coord)) = (![0, q' 0, q' 1], ![1, 0, 0]) := by
        refine Prod.ext (funext fun i => by fin_cases i <;> simp [pt, q', Matrix.vecHead, Matrix.vecTail])
          (funext fun i => by fin_cases i <;> simp [pt])
      rw [heq]; exact hH_L0 t ht μ hμ _ ⟨hPt_mem q' hs, rfl, rfl, rfl, one_ne_zero⟩
    · filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by norm_num : (1 : ℂ) + 0 ≠ 0)] with s hs
      have heq : pt + s • ((0 : F1Coord), Pi.single 0 1) = (![0, q 0, q 1], ![1 + s, 0, 0]) := by
        refine Prod.ext (funext fun i => by fin_cases i <;> simp [pt])
          (funext fun i => by fin_cases i <;> simp [pt, Matrix.vecHead, Matrix.vecTail])
      rw [heq]
      have hmem : ((![0, q 0, q 1], ![1 + s, 0, 0]) : F1PhasePt) ∈ h2ConicTube 0 r_big := by
        rw [hTube_eq]
        refine ⟨hs, ?_, by simp [hrb_pos], by simp [hrb_pos], by simp [hrb_pos]⟩
        simpa [g1BaseQ, show (![q 0, q 1] : G1Q) = q from funext fun i => by fin_cases i <;> rfl] using hq
      exact hH_L0 t ht μ hμ _ ⟨hmem, rfl, rfl, rfl, hs⟩
  have hχ_ode : ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big, ∀ k : Fin 2,
      deriv (fun u => χ μ u q k) t =
        g2CoeffV (B μ t) 0 q * fderiv ℂ (fun x => χ μ t x k) q (Pi.single 0 1) +
        g2CoeffV (B μ t) 1 q * fderiv ℂ (fun x => χ μ t x k) q (Pi.single 1 1) := by
    intro t ht q hq k
    set pt : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
    have hODE := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ pt (hPt_mem q hq) k.succ).1
    have hev_t : (fun τ => (Φ τ μ pt).1 k.succ) =ᶠ[𝓝 t] fun τ => χ μ τ q k :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hFlow.1.1.mem_nhds ht, fun τ hτ => by
        dsimp only; rw [hΦ_L0 τ hτ μ hμ q hq 1 one_ne_zero]; fin_cases k <;> rfl⟩
    have hderiv_eq : deriv (fun u => χ μ u q k) t = f1Poisson (H t μ) (fun w => (Φ t μ w).1 k.succ) pt :=
      (hODE.congr_of_eventuallyEq hev_t.symm).deriv
    rw [hderiv_eq, f1Poisson, Fin.sum_univ_three]
    have hdL0 := hH_dL0 t ht q hq
    have hΦa : DifferentiableAt ℂ (fun w => (Φ t μ w).1 k.succ) pt :=
      ((((ContinuousLinearMap.proj (R := ℂ) k.succ).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp
        (AnalyticAt.comp (f := fun w : F1PhasePt => (t, μ, w))
          (hFlow.2.2.2.2.2.2.2.2.2.2.2.1 (t, μ, pt) ⟨ht, hμ, hPt_mem q hq⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id)))).differentiableAt
    have hDP0_Φ : f1DP 0 (fun w => (Φ t μ w).1 k.succ) pt = 0 := by
      have hline : HasDerivAt (fun s : ℂ => pt + s • ((0 : F1Coord), Pi.single 0 1)) (0, Pi.single 0 1) 0 := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const ((0 : F1Coord), Pi.single 0 1)).const_add pt
      have hΦa' : HasFDerivAt (fun w => (Φ t μ w).1 k.succ) (fderiv ℂ (fun w => (Φ t μ w).1 k.succ) pt)
          (pt + (0 : ℂ) • ((0 : F1Coord), Pi.single 0 1)) := by
        simpa only [zero_smul, add_zero] using hΦa.hasFDerivAt
      have hd1 : HasDerivAt (fun s : ℂ => (Φ t μ (pt + s • ((0 : F1Coord), Pi.single 0 1))).1 k.succ)
          (f1DP 0 (fun w => (Φ t μ w).1 k.succ) pt) 0 := by
        simpa only [Function.comp_def, f1DP] using hΦa'.comp_hasDerivAt 0 hline
      have hev : (fun s : ℂ => (Φ t μ (pt + s • ((0 : F1Coord), Pi.single 0 1))).1 k.succ) =ᶠ[𝓝 (0 : ℂ)]
          fun _ => χ μ t q k := by
        filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by norm_num : (1 : ℂ) + 0 ≠ 0)] with s hs
        have hEq : pt + s • ((0 : F1Coord), Pi.single 0 1) = (![0, q 0, q 1], ![1 + s, 0, 0]) := by
          refine Prod.ext (funext fun i => by fin_cases i <;> simp [pt])
            (funext fun i => by fin_cases i <;> simp [pt, Matrix.vecHead, Matrix.vecTail])
        rw [hEq, hΦ_L0 t ht μ hμ q hq (1 + s) hs]; fin_cases k <;> rfl
      exact hd1.unique ((hasDerivAt_const (0 : ℂ) (χ μ t q k)).congr_of_eventuallyEq hev)
    have hDY_Φ : ∀ j : Fin 2, f1DY j.succ (fun w => (Φ t μ w).1 k.succ) pt =
        fderiv ℂ (fun x => χ μ t x k) q (Pi.single j 1) := fun j => by
      let emb : G1Q →L[ℂ] F1PhasePt :=
        (ContinuousLinearMap.pi fun a : Fin 3 => match a with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
          | ⟨2, _⟩ => ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).prod 0
      have hemb_add : ∀ x : G1Q, (![0, x 0, x 1], (![1, 0, 0] : F1Coord)) = ((0, ![1, 0, 0]) : F1PhasePt) + emb x := fun x => by
        refine Prod.ext (funext fun i => by fin_cases i <;> simp [emb])
          (funext fun i => by fin_cases i <;> simp [emb])
      have hev : (fun x : G1Q => (Φ t μ (((0, ![1, 0, 0]) : F1PhasePt) + emb x)).1 k.succ) =ᶠ[𝓝 q]
          fun x => χ μ t x k :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hq, fun x hx => by
          dsimp only; rw [← hemb_add x, hΦ_L0 t ht μ hμ x hx 1 one_ne_zero]; fin_cases k <;> rfl⟩
      have hdL : HasFDerivAt (fun x : G1Q => (Φ t μ (((0, ![1, 0, 0]) : F1PhasePt) + emb x)).1 k.succ)
          ((fderiv ℂ (fun w => (Φ t μ w).1 k.succ) pt).comp emb) q := by
        have hadd : HasFDerivAt (fun x : G1Q => ((0, ![1, 0, 0]) : F1PhasePt) + emb x) emb q :=
          emb.hasFDerivAt.const_add ((0, ![1, 0, 0]) : F1PhasePt)
        have hΦa' : HasFDerivAt (fun w => (Φ t μ w).1 k.succ) (fderiv ℂ (fun w => (Φ t μ w).1 k.succ) pt)
            (((0, ![1, 0, 0]) : F1PhasePt) + emb q) := by
          simpa only [← hemb_add q] using hΦa.hasFDerivAt
        exact hΦa'.comp q hadd
      have hEq := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single j 1)) (hdL.congr_of_eventuallyEq hev.symm).fderiv
      have hemb_j : emb (Pi.single j 1) = (Pi.single j.succ 1, (0 : F1Coord)) := by
        refine Prod.ext (funext fun i => by fin_cases j <;> fin_cases i <;> simp [emb])
          (funext fun i => by fin_cases i <;> simp [emb])
      simpa [f1DY, hemb_j] using hEq.symm
    rw [hdL0.1, hdL0.2.1, hdL0.2.2, hDP0_Φ,
      show f1DY 1 (fun w => (Φ t μ w).1 k.succ) pt = fderiv ℂ (fun x => χ μ t x k) q (Pi.single 0 1) from hDY_Φ 0,
      show f1DY 2 (fun w => (Φ t μ w).1 k.succ) pt = fderiv ℂ (fun x => χ μ t x k) q (Pi.single 1 1) from hDY_Φ 1,
      hCoeffV_eq t ht 0 q hq, hCoeffV_eq t ht 1 q hq]
    dsimp only [pt]
    rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
    ring
  have hlam_ode : ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      deriv (fun u => lam μ u q) t =
        g2CoeffV (B μ t) 0 q * fderiv ℂ (lam μ t) q (Pi.single 0 1) +
        g2CoeffV (B μ t) 1 q * fderiv ℂ (lam μ t) q (Pi.single 1 1) -
        g2CoeffB (B μ t) q * lam μ t q := by
    intro t ht q hq
    set pt : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
    have hODE := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht μ hμ pt (hPt_mem q hq) 0).2
    have hev_t : (fun τ => (Φ τ μ pt).2 0) =ᶠ[𝓝 t] fun τ => lam μ τ q :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hFlow.1.1.mem_nhds ht, fun τ hτ => by
        dsimp only; rw [hΦ_L0 τ hτ μ hμ q hq 1 one_ne_zero]; simp⟩
    have hderiv_eq : deriv (fun u => lam μ u q) t = f1Poisson (H t μ) (fun w => (Φ t μ w).2 0) pt :=
      (hODE.congr_of_eventuallyEq hev_t.symm).deriv
    rw [hderiv_eq, f1Poisson, Fin.sum_univ_three]
    have hdL0 := hH_dL0 t ht q hq
    have hΦa : DifferentiableAt ℂ (fun w => (Φ t μ w).2 0) pt :=
      ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp
        (AnalyticAt.comp (f := fun w : F1PhasePt => (t, μ, w))
          (hFlow.2.2.2.2.2.2.2.2.2.2.2.1 (t, μ, pt) ⟨ht, hμ, hPt_mem q hq⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id)))).differentiableAt
    have hDP0_Φ : f1DP 0 (fun w => (Φ t μ w).2 0) pt = lam μ t q := by
      have hline : HasDerivAt (fun s : ℂ => pt + s • ((0 : F1Coord), Pi.single 0 1)) (0, Pi.single 0 1) 0 := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const ((0 : F1Coord), Pi.single 0 1)).const_add pt
      have hΦa' : HasFDerivAt (fun w => (Φ t μ w).2 0) (fderiv ℂ (fun w => (Φ t μ w).2 0) pt)
          (pt + (0 : ℂ) • ((0 : F1Coord), Pi.single 0 1)) := by
        simpa only [zero_smul, add_zero] using hΦa.hasFDerivAt
      have hd1 : HasDerivAt (fun s : ℂ => (Φ t μ (pt + s • ((0 : F1Coord), Pi.single 0 1))).2 0)
          (f1DP 0 (fun w => (Φ t μ w).2 0) pt) 0 := by
        simpa only [Function.comp_def, f1DP] using hΦa'.comp_hasDerivAt 0 hline
      have hev : (fun s : ℂ => (Φ t μ (pt + s • ((0 : F1Coord), Pi.single 0 1))).2 0) =ᶠ[𝓝 (0 : ℂ)]
          fun s => lam μ t q * (1 + s) := by
        filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by norm_num : (1 : ℂ) + 0 ≠ 0)] with s hs
        have hEq : pt + s • ((0 : F1Coord), Pi.single 0 1) = (![0, q 0, q 1], ![1 + s, 0, 0]) := by
          refine Prod.ext (funext fun i => by fin_cases i <;> simp [pt])
            (funext fun i => by fin_cases i <;> simp [pt, Matrix.vecHead, Matrix.vecTail])
        rw [hEq, hΦ_L0 t ht μ hμ q hq (1 + s) hs]; rfl
      have hd2 : HasDerivAt (fun s : ℂ => lam μ t q * (1 + s)) (lam μ t q) 0 := by
        simpa using ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hasDerivAt_id (0 : ℂ))).const_mul (lam μ t q)
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    have hDY_Φ : ∀ j : Fin 2, f1DY j.succ (fun w => (Φ t μ w).2 0) pt =
        fderiv ℂ (lam μ t) q (Pi.single j 1) := fun j => by
      let emb : G1Q →L[ℂ] F1PhasePt :=
        (ContinuousLinearMap.pi fun a : Fin 3 => match a with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
          | ⟨2, _⟩ => ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).prod 0
      have hemb_add : ∀ x : G1Q, (![0, x 0, x 1], (![1, 0, 0] : F1Coord)) = ((0, ![1, 0, 0]) : F1PhasePt) + emb x := fun x => by
        refine Prod.ext (funext fun i => by fin_cases i <;> simp [emb])
          (funext fun i => by fin_cases i <;> simp [emb])
      have hev : (fun x : G1Q => (Φ t μ (((0, ![1, 0, 0]) : F1PhasePt) + emb x)).2 0) =ᶠ[𝓝 q]
          fun x => lam μ t x :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hq, fun x hx => by
          dsimp only; rw [← hemb_add x, hΦ_L0 t ht μ hμ x hx 1 one_ne_zero]; simp⟩
      have hdL : HasFDerivAt (fun x : G1Q => (Φ t μ (((0, ![1, 0, 0]) : F1PhasePt) + emb x)).2 0)
          ((fderiv ℂ (fun w => (Φ t μ w).2 0) pt).comp emb) q := by
        have hadd : HasFDerivAt (fun x : G1Q => ((0, ![1, 0, 0]) : F1PhasePt) + emb x) emb q :=
          emb.hasFDerivAt.const_add ((0, ![1, 0, 0]) : F1PhasePt)
        have hΦa' : HasFDerivAt (fun w => (Φ t μ w).2 0) (fderiv ℂ (fun w => (Φ t μ w).2 0) pt)
            (((0, ![1, 0, 0]) : F1PhasePt) + emb q) := by
          simpa only [← hemb_add q] using hΦa.hasFDerivAt
        exact hΦa'.comp q hadd
      have hEq := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single j 1)) (hdL.congr_of_eventuallyEq hev.symm).fderiv
      have hemb_j : emb (Pi.single j 1) = (Pi.single j.succ 1, (0 : F1Coord)) := by
        refine Prod.ext (funext fun i => by fin_cases j <;> fin_cases i <;> simp [emb])
          (funext fun i => by fin_cases i <;> simp [emb])
      simpa [f1DY, hemb_j] using hEq.symm
    rw [hdL0.1, hdL0.2.1, hdL0.2.2, hDP0_Φ,
      show f1DY 1 (fun w => (Φ t μ w).2 0) pt = fderiv ℂ (lam μ t) q (Pi.single 0 1) from hDY_Φ 0,
      show f1DY 2 (fun w => (Φ t μ w).2 0) pt = fderiv ℂ (lam μ t) q (Pi.single 1 1) from hDY_Φ 1,
      hCoeffB_eq t ht q hq, hCoeffV_eq t ht 0 q hq, hCoeffV_eq t ht 1 q hq]
    dsimp only [pt]
    rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
    ring
  have hJ_ode : ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_big,
      deriv (fun u => J μ u q) t =
        g2CoeffV (B μ t) 0 q * fderiv ℂ (J μ t) q (Pi.single 0 1) +
        g2CoeffV (B μ t) 1 q * fderiv ℂ (J μ t) q (Pi.single 1 1) +
        (1 / 2 : ℂ) * g2DivV (B μ t) q * J μ t q := by
    intro t ht q hq
    let F : Fin 2 → ℂ × G1Q → ℂ := fun k p => χ μ p.1 p.2 k
    have hF_ana : ∀ k : Fin 2, AnalyticOnNhd ℂ (F k) (D_t ×ˢ Metric.ball (0 : G1Q) r_big) := fun k p hp =>
      AnalyticAt.comp (f := fun z : ℂ × G1Q => ((μ, z.1), z.2))
        (hχ_ana k ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
        (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_fst) analyticAt_snd)
    have hV_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (g2CoeffV (B μ t) i) (Metric.ball (0 : G1Q) r_big) := fun i x hx => by
      have hH_dp : AnalyticAt ℂ (f1DP i.succ (H t μ)) (![0, x 0, x 1], ![1, 0, 0]) := by
        have hHa : AnalyticAt ℂ (H t μ) (![0, x 0, x 1], ![1, 0, 0]) :=
          AnalyticAt.comp (f := fun w : F1PhasePt => (t, μ, w))
            (hFlow.2.2.2.2.2.2.2.2.2.1 (t, μ, (![0, x 0, x 1], ![1, 0, 0])) ⟨ht, hμ, hPt_mem x hx⟩)
            (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id))
        exact DirectionalDerivatives.analyticAt_directional hHa (0, Pi.single i.succ 1)
      have hLift : AnalyticAt ℂ (fun y : G1Q => ((![0, y 0, y 1], ![1, 0, 0]) : F1PhasePt)) x :=
        h2_analyticAt_prod (h2_analyticAt_fin3 analyticAt_const
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt x)
          ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt x)) analyticAt_const
      have hev : (fun y : G1Q => f1DP i.succ (H t μ) (![0, y 0, y 1], ![1, 0, 0])) =ᶠ[𝓝 x]
          g2CoeffV (B μ t) i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hx,
          fun y hy => (hCoeffV_eq t ht i y hy).symm⟩
      exact (AnalyticAt.comp (g := f1DP i.succ (H t μ))
        (f := fun y : G1Q => ((![0, y 0, y 1], ![1, 0, 0]) : F1PhasePt)) hH_dp hLift).congr hev
    have hdJac : ∀ k j : Fin 2,
        HasDerivAt (fun u => fderiv ℂ (fun x => χ μ u x k) q (Pi.single j 1))
          (fderiv ℂ (g2CoeffV (B μ t) 0) q (Pi.single j 1) * fderiv ℂ (fun x => χ μ t x k) q (Pi.single 0 1) +
           fderiv ℂ (g2CoeffV (B μ t) 1) q (Pi.single j 1) * fderiv ℂ (fun x => χ μ t x k) q (Pi.single 1 1) +
           g2CoeffV (B μ t) 0 q * fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single j 1)) q (Pi.single 0 1) +
           g2CoeffV (B μ t) 1 q * fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single j 1)) q (Pi.single 1 1)) t := by
      intro k j
      have hev_u : (fun u => fderiv ℂ (fun x => χ μ u x k) q (Pi.single j 1)) =ᶠ[𝓝 t]
          fun u => fderiv ℂ (F k) (u, q) (0, Pi.single j 1) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hFlow.1.1.mem_nhds ht, fun u hu =>
          h2_fderiv_mk_right (hF_ana k (u, q) ⟨hu, hq⟩).differentiableAt (Pi.single j 1)⟩
      have hd1 := (h2_hasDerivAt_mk_left_comp
        (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (0, Pi.single j 1)).differentiableAt).congr_of_eventuallyEq hev_u
      refine hd1.congr_deriv ?_
      change DirectionalDerivatives.directional (1, 0) (DirectionalDerivatives.directional (0, Pi.single j 1) (F k)) (t, q) = _
      rw [DirectionalDerivatives.directional_commute (hF_ana k (t, q) ⟨ht, hq⟩) (1, 0) (0, Pi.single j 1)]
      have hev_dt : (fun x : G1Q => fderiv ℂ (F k) (t, x) (1, 0)) =ᶠ[𝓝 q]
          fun x => g2CoeffV (B μ t) 0 x * fderiv ℂ (fun y => χ μ t y k) x (Pi.single 0 1) +
            g2CoeffV (B μ t) 1 x * fderiv ℂ (fun y => χ μ t y k) x (Pi.single 1 1) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hq, fun x hx => by
          dsimp only; rw [← (h2_hasDerivAt_mk_left_comp (hF_ana k (t, x) ⟨ht, hx⟩).differentiableAt).deriv]
          exact hχ_ode t ht x hx k⟩
      have hfd_lhs : HasFDerivAt (fun x : G1Q => fderiv ℂ (F k) (t, x) (1, 0))
          ((fderiv ℂ (fun p => fderiv ℂ (F k) p (1, 0)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ G1Q)) q :=
        (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (1, 0)).differentiableAt.hasFDerivAt.comp q
          (h2_hasFDerivAt_mk_right t q)
      have hDq_ana : ∀ a : Fin 2, AnalyticAt ℂ (fun x : G1Q => fderiv ℂ (fun y => χ μ t y k) x (Pi.single a 1)) q := fun a => by
        have hev_a : (fun x : G1Q => fderiv ℂ (F k) (t, x) (0, Pi.single a 1)) =ᶠ[𝓝 q]
            fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single a 1) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hq, fun x hx =>
            (h2_fderiv_mk_right (hF_ana k (t, x) ⟨ht, hx⟩).differentiableAt (Pi.single a 1)).symm⟩
        exact (AnalyticAt.comp (f := fun x : G1Q => (t, x))
          (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (0, Pi.single a 1))
          (h2_analyticAt_prod analyticAt_const analyticAt_id)).congr hev_a
      have hfd_rhs := (((hV_ana 0 q hq).differentiableAt.hasFDerivAt.fun_mul (hDq_ana 0).differentiableAt.hasFDerivAt).fun_add
        ((hV_ana 1 q hq).differentiableAt.hasFDerivAt.fun_mul (hDq_ana 1).differentiableAt.hasFDerivAt))
      have hEq_fd := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single j 1)) (hfd_lhs.unique (hfd_rhs.congr_of_eventuallyEq hev_dt))
      have hcomm_0 : fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single 0 1)) q (Pi.single j 1) =
          fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single j 1)) q (Pi.single 0 1) := by
        have hfk : AnalyticAt ℂ (fun y : G1Q => χ μ t y k) q :=
          AnalyticAt.comp (f := fun y : G1Q => (t, y)) (hF_ana k (t, q) ⟨ht, hq⟩)
            (h2_analyticAt_prod analyticAt_const analyticAt_id)
        exact DirectionalDerivatives.directional_commute hfk (Pi.single j 1) (Pi.single 0 1)
      have hcomm_1 : fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single 1 1)) q (Pi.single j 1) =
          fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single j 1)) q (Pi.single 1 1) := by
        have hfk : AnalyticAt ℂ (fun y : G1Q => χ μ t y k) q :=
          AnalyticAt.comp (f := fun y : G1Q => (t, y)) (hF_ana k (t, q) ⟨ht, hq⟩)
            (h2_analyticAt_prod analyticAt_const analyticAt_id)
        exact DirectionalDerivatives.directional_commute hfk (Pi.single j 1) (Pi.single 1 1)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul] at hEq_fd
      change fderiv ℂ (fun p => fderiv ℂ (F k) p (1, 0)) (t, q) (0, Pi.single j 1) = _
      rw [hEq_fd, hcomm_0, hcomm_1]; ring
    have hJt_a : AnalyticAt ℂ (fun u => J μ u q) t :=
      AnalyticAt.comp (f := fun u : ℂ => ((μ, u), q)) (hJ_ana ((μ, t), q) ⟨⟨hμ, ht⟩, hq⟩)
        (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_id) analyticAt_const)
    have hJq_a : AnalyticAt ℂ (J μ t) q :=
      AnalyticAt.comp (f := fun x : G1Q => ((μ, t), x)) (hJ_ana ((μ, t), q) ⟨⟨hμ, ht⟩, hq⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id)
    have hdJ2_t : HasDerivAt (fun u => J μ u q * J μ u q) (2 * J μ t q * deriv (fun u => J μ u q) t) t := by
      convert hJt_a.differentiableAt.hasDerivAt.fun_mul hJt_a.differentiableAt.hasDerivAt using 1
      ring
    have hdet_ev_t : (fun u => J μ u q * J μ u q) =ᶠ[𝓝 t]
        fun u => fderiv ℂ (fun x => χ μ u x 0) q (Pi.single 0 1) * fderiv ℂ (fun x => χ μ u x 1) q (Pi.single 1 1) -
          fderiv ℂ (fun x => χ μ u x 0) q (Pi.single 1 1) * fderiv ℂ (fun x => χ μ u x 1) q (Pi.single 0 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hFlow.1.1.mem_nhds ht, fun u hu => by
        dsimp only; rw [← pow_two, (hDet μ hμ u hu q hq).2.2]; simp [g2JacQ, Matrix.det_fin_two]⟩
    have hdDet_t := ((hdJac 0 0).fun_mul (hdJac 1 1)).fun_sub ((hdJac 0 1).fun_mul (hdJac 1 0))
    have h2Jdt := hdJ2_t.unique (hdDet_t.congr_of_eventuallyEq hdet_ev_t)
    have hDq_ana_t : ∀ k j : Fin 2, AnalyticAt ℂ (fun x : G1Q => fderiv ℂ (fun y => χ μ t y k) x (Pi.single j 1)) q := fun k j => by
      have hev_a : (fun x : G1Q => fderiv ℂ (F k) (t, x) (0, Pi.single j 1)) =ᶠ[𝓝 q]
          fun x => fderiv ℂ (fun y => χ μ t y k) x (Pi.single j 1) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hq, fun x hx =>
          (h2_fderiv_mk_right (hF_ana k (t, x) ⟨ht, hx⟩).differentiableAt (Pi.single j 1)).symm⟩
      exact (AnalyticAt.comp (f := fun x : G1Q => (t, x))
        (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (0, Pi.single j 1))
        (h2_analyticAt_prod analyticAt_const analyticAt_id)).congr hev_a
    have hdet_ev_q : (fun x => J μ t x * J μ t x) =ᶠ[𝓝 q]
        fun x => fderiv ℂ (fun y => χ μ t y 0) x (Pi.single 0 1) * fderiv ℂ (fun y => χ μ t y 1) x (Pi.single 1 1) -
          fderiv ℂ (fun y => χ μ t y 0) x (Pi.single 1 1) * fderiv ℂ (fun y => χ μ t y 1) x (Pi.single 0 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hq, fun x hx => by
        dsimp only; rw [← pow_two, (hDet μ hμ t ht x hx).2.2]; simp [g2JacQ, Matrix.det_fin_two]⟩
    have hfd_J2 := hJq_a.differentiableAt.hasFDerivAt.fun_mul hJq_a.differentiableAt.hasFDerivAt
    have hfd_det := ((hDq_ana_t 0 0).differentiableAt.hasFDerivAt.fun_mul (hDq_ana_t 1 1).differentiableAt.hasFDerivAt).fun_sub
      ((hDq_ana_t 0 1).differentiableAt.hasFDerivAt.fun_mul (hDq_ana_t 1 0).differentiableAt.hasFDerivAt)
    have h2Jdq : ∀ i : Fin 2, 2 * J μ t q * fderiv ℂ (J μ t) q (Pi.single i 1) =
        fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y 0) x (Pi.single 0 1)) q (Pi.single i 1) *
          fderiv ℂ (fun x => χ μ t x 1) q (Pi.single 1 1) +
        fderiv ℂ (fun x => χ μ t x 0) q (Pi.single 0 1) *
          fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y 1) x (Pi.single 1 1)) q (Pi.single i 1) -
        (fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y 0) x (Pi.single 1 1)) q (Pi.single i 1) *
          fderiv ℂ (fun x => χ μ t x 1) q (Pi.single 0 1) +
        fderiv ℂ (fun x => χ μ t x 0) q (Pi.single 1 1) *
          fderiv ℂ (fun x => fderiv ℂ (fun y => χ μ t y 1) x (Pi.single 0 1)) q (Pi.single i 1)) := fun i => by
      have h := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single i 1)) (hfd_J2.unique (hfd_det.congr_of_eventuallyEq hdet_ev_q))
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
      linear_combination h
    have hdiv_eq : g2DivV (B μ t) q =
        fderiv ℂ (g2CoeffV (B μ t) 0) q (Pi.single 0 1) +
        fderiv ℂ (g2CoeffV (B μ t) 1) q (Pi.single 1 1) := by
      have h1 : ∀ i : Fin 2, g1ModDq i (fun qt => g2CoeffV (B μ t) i qt.1) (q, 1) =
          fderiv ℂ (g2CoeffV (B μ t) i) q (Pi.single i 1) := fun i => by
        have hfd : HasFDerivAt (g2CoeffV (B μ t) i ∘ Prod.fst)
            ((fderiv ℂ (g2CoeffV (B μ t) i) q).comp (ContinuousLinearMap.fst ℂ G1Q ℂ)) (q, (1 : ℂ)) :=
          (hV_ana i q hq).differentiableAt.hasFDerivAt.comp (q, (1 : ℂ))
            (ContinuousLinearMap.fst ℂ G1Q ℂ).hasFDerivAt
        rw [g1ModDq, show (fun qt : G1ModPt => g2CoeffV (B μ t) i qt.1) = g2CoeffV (B μ t) i ∘ Prod.fst from rfl, hfd.fderiv]
        rfl
      simp [g2DivV, h1 0, h1 1]
    have hJne : J μ t q ≠ 0 := (hDet μ hμ t ht q hq).2.1
    have hJsq : (J μ t q) ^ 2 =
        fderiv ℂ (fun x => χ μ t x 0) q (Pi.single 0 1) * fderiv ℂ (fun x => χ μ t x 1) q (Pi.single 1 1) -
        fderiv ℂ (fun x => χ μ t x 0) q (Pi.single 1 1) * fderiv ℂ (fun x => χ μ t x 1) q (Pi.single 0 1) := by
      rw [(hDet μ hμ t ht q hq).2.2]; simp [g2JacQ, Matrix.det_fin_two]
    have hmul2 : 2 * J μ t q * deriv (fun u => J μ u q) t =
        2 * J μ t q * (g2CoeffV (B μ t) 0 q * fderiv ℂ (J μ t) q (Pi.single 0 1) +
          g2CoeffV (B μ t) 1 q * fderiv ℂ (J μ t) q (Pi.single 1 1) +
          (1 / 2 : ℂ) * g2DivV (B μ t) q * J μ t q) := by
      rw [hdiv_eq]
      linear_combination h2Jdt - g2CoeffV (B μ t) 0 q * h2Jdq 0 - g2CoeffV (B μ t) 1 q * h2Jdq 1 -
        (fderiv ℂ (g2CoeffV (B μ t) 0) q (Pi.single 0 1) + fderiv ℂ (g2CoeffV (B μ t) 1) q (Pi.single 1 1)) * hJsq
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hJne) hmul2
  exact ⟨hFlow.1.1, hFlow.1.2.1, hFlow.1.2.2,
    Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.ball_subset_ball hr01, Metric.ball_subset_ball hr12, Metric.ball_subset_ball hr2b,
    fun i p hp => AnalyticAt.comp (f := fun z : ℂ × G1Q => ((μ, z.1), z.2))
      (hχ_ana i ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_fst) analyticAt_snd),
    fun i p hp => AnalyticAt.comp (f := fun z : ℂ × G1Q => ((μ, z.1), z.2))
      (hχInv_ana i ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_fst) analyticAt_snd),
    fun p hp => AnalyticAt.comp (f := fun z : ℂ × G1Q => ((μ, z.1), z.2))
      (hlam_ana ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_fst) analyticAt_snd),
    fun p hp => AnalyticAt.comp (f := fun z : ℂ × G1Q => ((μ, z.1), z.2))
      (hJ_ana ((μ, p.1), p.2) ⟨⟨hμ, hp.1⟩, hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_fst) analyticAt_snd),
    fun a ha q hq => hMaps01 μ hμ a ha q hq,
    fun a ha q hq => hMaps12 μ hμ a ha q hq,
    fun a ha q hq => hMaps2b μ hμ a ha q hq,
    fun a ha q hq => hDet μ hμ a ha q hq,
    fun q hq => hAt0 μ hμ q hq,
    fun a ha q hq => ⟨hχ_ode a ha q hq, hlam_ode a ha q hq, hJ_ode a ha q hq⟩⟩

/-! ### Section 4: Normalized Forward & Backward Module Generators (`h4b2b_normalized_generator`) -/

private def h4b2bShearMat (s : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, s * C 0 0, s * C 0 1;
     0, 1, s * C 1 0, s * C 1 1;
     0, 0, 1, 0;
     0, 0, 0, 1]

private lemma h4b2bShearMat_isCSp4 (s : ℂ) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hSym : C 0 1 = C 1 0) : h2IsCSp4 1 (h4b2bShearMat s C) := by
  refine ⟨one_ne_zero, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h4b2bShearMat, h2J4, Matrix.mul_apply, Fin.sum_univ_four, hSym]

private lemma h4b2bShearMat_mul_inv (s : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    h4b2bShearMat s C * h4b2bShearMat (-s) C = 1 ∧
    h4b2bShearMat (-s) C * h4b2bShearMat s C = 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h4b2bShearMat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma h4b2bShearMat_L0 (s : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (q : G1Q) :
    h2WeightedLeading 1 (h4b2bShearMat s C) (0, q, 0) = (0, q, 0) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp [h2WeightedLeading, h2LeadingQuad, h2ToSymp, h4b2bShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases i <;> simp [h2WeightedLeading, h2FromSymp, h2ToSymp, h4b2bShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases i <;> simp [h2WeightedLeading, h2FromSymp, h2ToSymp, h4b2bShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma h4b2bShearMat_zero (C : Matrix (Fin 2) (Fin 2) ℂ) (x : H2ContactPt) :
    h2WeightedLeading 1 (h4b2bShearMat 0 C) x = x := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp [h2WeightedLeading, h2LeadingQuad, h2ToSymp, h4b2bShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases i <;> simp [h2WeightedLeading, h2FromSymp, h2ToSymp, h4b2bShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases i <;> simp [h2WeightedLeading, h2FromSymp, h2ToSymp, h4b2bShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma h4b2bShearMat_inv_eq (s : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (h4b2bShearMat s C)⁻¹ = h4b2bShearMat (-s) C :=
  Matrix.inv_eq_right_inv (h4b2bShearMat_mul_inv s C).1

/-- Helper 1a: Contact reduction of `Φ1`, `Φ1Inv` to `(Phi1_c, Phi1Inv_c, mu1)` on a ball around `(μ0, 0)`. -/
private lemma h4b2b_contact_reduction
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_1 : Set E_μ} {μ0 : E_μ} {r0 : ℝ}
    {Φ1 Φ1Inv : E_μ → F1PhasePt → F1PhasePt}
    {χ1 χ1Inv : E_μ → H3ModQ → H3ModQ} {lam1 J1 : E_μ → H3ModQ → ℂ}
    (hOΩ1 : IsOpen Ω_1) (hμ0 : μ0 ∈ Ω_1) (hr0 : 0 < r0)
    (hΦ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hΦ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hNorm0 : ∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1)
    (hBase : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
      lam1 μ q ≠ 0 ∧ J1 μ q ≠ 0 ∧ (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det ∧
      (χ1 μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1Inv μ (χ1 μ q) = q) ∧
      (χ1Inv μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1 μ (χ1Inv μ q) = q))
    (hPhase : ∀ μ ∈ Ω_1,
      (∀ pt ∈ h2ConicTube 0 r0,
        (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
        (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
        Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
        Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ Metric.ball (0 : H3ModQ) r0, ∀ t : ℂ, t ≠ 0 →
        Φ1 μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1 μ q 0, χ1 μ q 1], ![lam1 μ q * t, 0, 0]) ∧
        Φ1Inv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1Inv μ q 0, χ1Inv μ q 1], ![(lam1 μ (χ1Inv μ q))⁻¹ * t, 0, 0]))) :
    ∃ (Ω_c : Set E_μ) (r_c : ℝ)
      (Phi1_c Phi1Inv_c : E_μ → H2ContactPt → H2ContactPt) (mu1 : E_μ → H2ContactPt → ℂ),
      IsOpen Ω_c ∧ μ0 ∈ Ω_c ∧ Ω_c ⊆ Ω_1 ∧ 0 < r_c ∧ r_c ≤ r0 ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1Inv_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => mu1 p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
      (∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c, mu1 μ x ≠ 0) ∧
      (∀ μ ∈ Ω_c, Phi1_c μ 0 = 0 ∧ Phi1Inv_c μ 0 = 0 ∧ mu1 μ 0 = 1) ∧
      (∀ μ ∈ Ω_c, ∀ q ∈ Metric.ball (0 : H3ModQ) r_c,
        Phi1_c μ (0, q, 0) = (0, χ1 μ q, 0) ∧ mu1 μ (0, q, 0) = (lam1 μ q)⁻¹ ∧
        Phi1Inv_c μ (0, q, 0) = (0, χ1Inv μ q, 0)) ∧
      (∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
        h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) = mu1 μ x * h2Alpha x v) ∧
      (∀ μ ∈ Ω_c, ∀ q ∈ h2ConicTube 0 r_c,
        Φ1 μ q = f1ContactSymplect (fun y => h2ToP9Pt (Phi1_c μ (p9ToH2Pt y)))
          (fun y => mu1 μ (p9ToH2Pt y)) q) ∧
      (∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c,
        (Phi1_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1Inv_c μ (Phi1_c μ x) = x) ∧
        (Phi1Inv_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1_c μ (Phi1Inv_c μ x) = x)) := by
  -- Step 1: Contact reduction Phi1_c, Phi1Inv_c, mu1 on a ball around (μ0, 0).
  let lift1 : H2ContactPt → F1PhasePt := fun x => f1ContactToPhase (h2ToP9Pt x) 1
  have hlift1_mem : ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, lift1 x ∈ h2ConicTube 0 r0 := fun x hx =>
    ⟨one_ne_zero, by
      show ‖p9ToH2Pt (f1PhaseToContact (lift1 x)) - 0‖ < r0
      simp only [lift1, h2_phaseToContact_contactToPhase _ one_ne_zero, h2_p9ToH2Pt_h2ToP9Pt, sub_zero]
      simpa [Metric.mem_ball, dist_zero_right] using hx⟩
  have hlift1_ana : ∀ x : H2ContactPt, AnalyticAt ℂ lift1 x := fun x => by
    obtain ⟨hz, hq0, hq1, hp0, hp1⟩ := h2_contactPt_coords_ana (analyticAt_id (𝕜 := ℂ) (z := x))
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 analyticAt_const (analyticAt_const.mul hp0) (analyticAt_const.mul hp1))
  have hPhi1_0 : ∀ μ ∈ Ω_1, Φ1 μ (lift1 0) = lift1 0 ∧ Φ1Inv μ (lift1 0) = lift1 0 := fun μ hμ => by
    have h0 := (hPhase μ hμ).2.2.2 0 (by simp [hr0]) 1 one_ne_zero
    have hN := hNorm0 μ hμ
    have hinv0 : χ1Inv μ 0 = 0 := by
      have h := (hBase μ hμ 0 (by simp [hr0])).2.2.2.1
      rw [hN.1] at h; exact h (by simp [hr0])
    have hl0 : lift1 0 = (![0, 0, 0], ![1, 0, 0]) := by
      refine Prod.ext (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt])
        (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt])
    rw [hl0]; constructor
    · simpa [hN.1, hN.2.2.1] using h0.1
    · simpa [hinv0, hN.2.2.1] using h0.2
  have hTube_open : IsOpen (h2ConicTube 0 r0) := (h2_conicTube_basics 0 r0).1
  have hΦ1_lift_cont : ContinuousOn (fun p : E_μ × H2ContactPt => Φ1 p.1 (lift1 p.2))
      (Ω_1 ×ˢ Metric.ball (0 : H2ContactPt) r0) :=
    hΦ1_ana.continuousOn.comp (continuousOn_fst.prodMk (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hlift1_ana x).continuousAt) |>.comp continuousOn_snd (Set.mapsTo_univ _ _)))
      (fun p hp => ⟨hp.1, hlift1_mem p.2 hp.2⟩)
  have hΦ1Inv_lift_cont : ContinuousOn (fun p : E_μ × H2ContactPt => Φ1Inv p.1 (lift1 p.2))
      (Ω_1 ×ˢ Metric.ball (0 : H2ContactPt) r0) :=
    hΦ1Inv_ana.continuousOn.comp (continuousOn_fst.prodMk (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hlift1_ana x).continuousAt) |>.comp continuousOn_snd (Set.mapsTo_univ _ _)))
      (fun p hp => ⟨hp.1, hlift1_mem p.2 hp.2⟩)
  have hmem0 : (μ0, (0 : H2ContactPt)) ∈ Ω_1 ×ˢ Metric.ball (0 : H2ContactPt) r0 := ⟨hμ0, by simp [hr0]⟩
  have hpre1 := (hΦ1_lift_cont.continuousAt ((hOΩ1.prod Metric.isOpen_ball).mem_nhds hmem0)).preimage_mem_nhds
    (hTube_open.mem_nhds (by rw [(hPhi1_0 μ0 hμ0).1]; exact hlift1_mem 0 (by simp [hr0])))
  have hpre2 := (hΦ1Inv_lift_cont.continuousAt ((hOΩ1.prod Metric.isOpen_ball).mem_nhds hmem0)).preimage_mem_nhds
    (hTube_open.mem_nhds (by rw [(hPhi1_0 μ0 hμ0).2]; exact hlift1_mem 0 (by simp [hr0])))
  obtain ⟨δc, hδc_pos, hδc_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hOΩ1.prod Metric.isOpen_ball).mem_nhds hmem0) (Filter.inter_mem hpre1 hpre2))
  let Ω_c : Set E_μ := Ω_1 ∩ Metric.ball μ0 δc
  let r_c : ℝ := min δc r0
  have hOΩc : IsOpen Ω_c := hOΩ1.inter Metric.isOpen_ball
  have hμ0c : μ0 ∈ Ω_c := ⟨hμ0, Metric.mem_ball_self hδc_pos⟩
  have hΩc_sub : Ω_c ⊆ Ω_1 := Set.inter_subset_left
  have hrc_pos : 0 < r_c := lt_min hδc_pos hr0
  have hrc_le : r_c ≤ r0 := min_le_right _ _
  have hLift_maps : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c,
      Φ1 μ (lift1 x) ∈ h2ConicTube 0 r0 ∧ Φ1Inv μ (lift1 x) ∈ h2ConicTube 0 r0 := fun μ hμ x hx => by
    have hd : dist (μ, x) (μ0, (0 : H2ContactPt)) < δc := by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hμ.2) ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
    exact (hδc_sub (Metric.mem_ball.mpr hd)).2
  let Phi1_c : E_μ → H2ContactPt → H2ContactPt := fun μ x => p9ToH2Pt (f1PhaseToContact (Φ1 μ (lift1 x)))
  let Phi1Inv_c : E_μ → H2ContactPt → H2ContactPt := fun μ x => p9ToH2Pt (f1PhaseToContact (Φ1Inv μ (lift1 x)))
  let mu1 : E_μ → H2ContactPt → ℂ := fun μ x => ((Φ1 μ (lift1 x)).2 0)⁻¹
  have hPhi1c_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1_c p.1 p.2)
      (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) := fun p hp =>
    AnalyticAt.comp (g := fun q : F1PhasePt => p9ToH2Pt (f1PhaseToContact q))
      (f := fun z : E_μ × H2ContactPt => Φ1 z.1 (lift1 z.2))
      (h2_pi_ana (hLift_maps p.1 hp.1 p.2 hp.2).1.1)
      (AnalyticAt.comp (f := fun z : E_μ × H2ContactPt => (z.1, lift1 z.2))
        (hΦ1_ana (p.1, lift1 p.2) ⟨hΩc_sub hp.1, hlift1_mem p.2 (Metric.ball_subset_ball hrc_le hp.2)⟩)
        (h2_analyticAt_prod analyticAt_fst ((hlift1_ana p.2).comp analyticAt_snd)))
  have hPhi1Invc_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1Inv_c p.1 p.2)
      (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) := fun p hp =>
    AnalyticAt.comp (g := fun q : F1PhasePt => p9ToH2Pt (f1PhaseToContact q))
      (f := fun z : E_μ × H2ContactPt => Φ1Inv z.1 (lift1 z.2))
      (h2_pi_ana (hLift_maps p.1 hp.1 p.2 hp.2).2.1)
      (AnalyticAt.comp (f := fun z : E_μ × H2ContactPt => (z.1, lift1 z.2))
        (hΦ1Inv_ana (p.1, lift1 p.2) ⟨hΩc_sub hp.1, hlift1_mem p.2 (Metric.ball_subset_ball hrc_le hp.2)⟩)
        (h2_analyticAt_prod analyticAt_fst ((hlift1_ana p.2).comp analyticAt_snd)))
  have hmu1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => mu1 p.1 p.2)
      (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) := fun p hp =>
    ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp
      (AnalyticAt.comp (f := fun z : E_μ × H2ContactPt => (z.1, lift1 z.2))
        (hΦ1_ana (p.1, lift1 p.2) ⟨hΩc_sub hp.1, hlift1_mem p.2 (Metric.ball_subset_ball hrc_le hp.2)⟩)
        (h2_analyticAt_prod analyticAt_fst ((hlift1_ana p.2).comp analyticAt_snd)))).inv
      (hLift_maps p.1 hp.1 p.2 hp.2).1.1
  have hmu1_ne : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c, mu1 μ x ≠ 0 :=
    fun μ hμ x hx => inv_ne_zero (hLift_maps μ hμ x hx).1.1
  have hPhi1c_0 : ∀ μ ∈ Ω_c, Phi1_c μ 0 = 0 ∧ Phi1Inv_c μ 0 = 0 ∧ mu1 μ 0 = 1 := fun μ hμ => by
    have h0 := hPhi1_0 μ (hΩc_sub hμ)
    refine ⟨?_, ?_, ?_⟩
    · simp only [Phi1_c, h0.1, lift1, h2_phaseToContact_contactToPhase _ one_ne_zero, h2_p9ToH2Pt_h2ToP9Pt]
    · simp only [Phi1Inv_c, h0.2, lift1, h2_phaseToContact_contactToPhase _ one_ne_zero, h2_p9ToH2Pt_h2ToP9Pt]
    · dsimp only [mu1]; rw [h0.1]; simp [lift1, f1ContactToPhase, h2ToP9Pt]
  have hPhi1c_L0 : ∀ μ ∈ Ω_c, ∀ q ∈ Metric.ball (0 : H3ModQ) r_c,
      Phi1_c μ (0, q, 0) = (0, χ1 μ q, 0) ∧ mu1 μ (0, q, 0) = (lam1 μ q)⁻¹ ∧
      Phi1Inv_c μ (0, q, 0) = (0, χ1Inv μ q, 0) := fun μ hμ q hq => by
    have hlq : lift1 (0, q, 0) = (![0, q 0, q 1], ![1, 0, 0]) := by
      refine Prod.ext (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt])
        (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt])
    have hL := (hPhase μ (hΩc_sub hμ)).2.2.2 q (Metric.ball_subset_ball hrc_le hq) 1 one_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · simp only [Phi1_c, hlq, hL.1, mul_one]
      refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> simp [p9ToH2Pt, f1PhaseToContact]))
    · simp [mu1, hlq, hL.1]
    · simp only [Phi1Inv_c, hlq, hL.2, mul_one]
      refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> simp [p9ToH2Pt, f1PhaseToContact]))
  have hPhi1c_cont : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
      h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) = mu1 μ x * h2Alpha x v := by
    intro μ hμ x hx v
    have hq_mem : lift1 x ∈ h2ConicTube 0 r0 := hlift1_mem x (Metric.ball_subset_ball hrc_le hx)
    have hΦq_mem : Φ1 μ (lift1 x) ∈ h2ConicTube 0 r0 := (hLift_maps μ hμ x hx).1
    have hΦ_fd : HasFDerivAt (Φ1 μ) (fderiv ℂ (Φ1 μ) (lift1 x)) (lift1 x) :=
      (AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w)) (hΦ1_ana (μ, lift1 x) ⟨hΩc_sub hμ, hq_mem⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hlift_fd : HasFDerivAt lift1 (fderiv ℂ lift1 x) x := (hlift1_ana x).differentiableAt.hasFDerivAt
    have hpi_fd : HasFDerivAt (fun q => p9ToH2Pt (f1PhaseToContact q))
        (fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) (Φ1 μ (lift1 x))) (Φ1 μ (lift1 x)) :=
      (h2_pi_ana hΦq_mem.1).differentiableAt.hasFDerivAt
    have hcomp_fd := (hpi_fd.comp x (hΦ_fd.comp x hlift_fd)).fderiv
    have hpi_alpha : ∀ (w : F1PhasePt) (hw : w ∈ f1ConicSector) (u : F1PhasePt),
        w.2 0 * h2Alpha (p9ToH2Pt (f1PhaseToContact w)) (fderiv ℂ (fun z => p9ToH2Pt (f1PhaseToContact z)) w u) =
          ∑ i : Fin 3, w.2 i * u.1 i := fun w hw u => by
      have hpd := (h2_pi_ana hw).differentiableAt.hasFDerivAt
      have h1 := ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp w hpd).unique
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
      have h2 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
        (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).hasFDerivAt.comp w hpd).unique
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
      have h3 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
          (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
        (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).hasFDerivAt.comp w hpd).unique
        ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
      have h0 : w.2 0 ≠ 0 := hw
      have hc1 : (fderiv ℂ (fun z => p9ToH2Pt (f1PhaseToContact z)) w u).1 = u.1 0 := congrArg (fun L => L u) h1
      have hc2 : (fderiv ℂ (fun z => p9ToH2Pt (f1PhaseToContact z)) w u).2.1 0 = u.1 1 := congrArg (fun L => L u) h2
      have hc3 : (fderiv ℂ (fun z => p9ToH2Pt (f1PhaseToContact z)) w u).2.1 1 = u.1 2 := congrArg (fun L => L u) h3
      rw [h2Alpha, hc1, hc2, hc3, Fin.sum_univ_three]
      change w.2 0 * (u.1 0 + (w.2 1 / w.2 0) * u.1 1 + (w.2 2 / w.2 0) * u.1 2) =
        w.2 0 * u.1 0 + w.2 1 * u.1 1 + w.2 2 * u.1 2
      field_simp [h0]
    have hlift_v : (fderiv ℂ lift1 x v).1 = ![v.1, v.2.1 0, v.2.1 1] := by
      let L1 : H2ContactPt →L[ℂ] F1Coord := ContinuousLinearMap.pi fun a : Fin 3 => match a with
        | ⟨0, _⟩ => ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))
        | ⟨1, _⟩ => ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
            (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
            (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
        | ⟨2, _⟩ => ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
            (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
            (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
      have hfeq : (fun y => (lift1 y).1) = (L1 : H2ContactPt → F1Coord) :=
        funext fun y => funext fun a => by fin_cases a <;> rfl
      have h1 : (ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (fderiv ℂ lift1 x) = L1 :=
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt.comp x hlift_fd).unique
          (by rw [show (⇑(ContinuousLinearMap.fst ℂ F1Coord F1Coord) ∘ lift1) = L1 from hfeq]; exact L1.hasFDerivAt)
      have h2 := congrArg (fun L : H2ContactPt →L[ℂ] F1Coord => L v) h1
      ext a; have ha := congrFun h2 a; fin_cases a <;> simpa [L1] using ha
    have hsymp := (hPhase μ (hΩc_sub hμ)).2.2.1 (lift1 x) hq_mem (fderiv ℂ lift1 x v)
    have hpi_lhs := hpi_alpha (Φ1 μ (lift1 x)) hΦq_mem.1 (fderiv ℂ (Φ1 μ) (lift1 x) (fderiv ℂ lift1 x v))
    have hcomp_val : fderiv ℂ (Phi1_c μ) x v =
        fderiv ℂ (fun q => p9ToH2Pt (f1PhaseToContact q)) (Φ1 μ (lift1 x)) (fderiv ℂ (Φ1 μ) (lift1 x) (fderiv ℂ lift1 x v)) :=
      congrArg (fun L => L v) hcomp_fd
    have hRHS : ∑ a : Fin 3, (lift1 x).2 a * (fderiv ℂ lift1 x v).1 a = h2Alpha x v := by
      rw [Fin.sum_univ_three, hlift_v]
      simp [lift1, f1ContactToPhase, h2ToP9Pt, h2Alpha]
    have hLHS : (Φ1 μ (lift1 x)).2 0 * h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) = h2Alpha x v := by
      rw [hcomp_val]; exact hpi_lhs.trans (hsymp.trans hRHS)
    have hne : (Φ1 μ (lift1 x)).2 0 ≠ 0 := hΦq_mem.1
    rw [← hLHS, show mu1 μ x * ((Φ1 μ (lift1 x)).2 0 * h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v)) =
      (mu1 μ x * (Φ1 μ (lift1 x)).2 0) * h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) by ring,
      inv_mul_cancel₀ hne, one_mul]
  have hΦ1_eq_symp : ∀ μ ∈ Ω_c, ∀ q ∈ h2ConicTube 0 r_c,
      Φ1 μ q = f1ContactSymplect (fun y => h2ToP9Pt (Phi1_c μ (p9ToH2Pt y)))
        (fun y => mu1 μ (p9ToH2Pt y)) q := fun μ hμ q hq => by
    set x := p9ToH2Pt (f1PhaseToContact q)
    have hx : x ∈ Metric.ball (0 : H2ContactPt) r_c := by simpa [x, Metric.mem_ball, dist_zero_right] using hq.2
    have hq_eq : q = ((lift1 x).1, q.2 0 • (lift1 x).2) := by
      refine Prod.ext (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt, x, p9ToH2Pt, f1PhaseToContact])
        (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt, x, p9ToH2Pt, f1PhaseToContact, mul_div_cancel₀ _ hq.1])
    have hhom := ((hPhase μ (hΩc_sub hμ)).2.1 (lift1 x) (hlift1_mem x (Metric.ball_subset_ball hrc_le hx)) (q.2 0) hq.1).1
    have hΦq : Φ1 μ q = ((Φ1 μ (lift1 x)).1, q.2 0 • (Φ1 μ (lift1 x)).2) := by
      conv_lhs => rw [hq_eq]; exact hhom
    have hΦx_ne : (Φ1 μ (lift1 x)).2 0 ≠ 0 := (hLift_maps μ hμ x hx).1.1
    have hpx : p9ToH2Pt (f1PhaseToContact q) = x := rfl
    rw [hΦq]
    simp only [f1ContactSymplect, Phi1_c, mu1, inv_inv, h2_h2ToP9Pt_p9ToH2Pt, hpx]
    refine Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
      (funext fun i => by
        fin_cases i
        · simp [f1ContactToPhase, f1PhaseToContact]; ring
        · simp [f1ContactToPhase, f1PhaseToContact, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hΦx_ne]
        · simp [f1ContactToPhase, f1PhaseToContact, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hΦx_ne])
  have hPhi1c_inv : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c,
      (Phi1_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1Inv_c μ (Phi1_c μ x) = x) ∧
      (Phi1Inv_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1_c μ (Phi1Inv_c μ x) = x) := by
    intro μ hμ x hx
    constructor
    · intro hfx
      have hne : (Φ1 μ (lift1 x)).2 0 ≠ 0 := (hLift_maps μ hμ x hx).1.1
      have h1 : Φ1 μ (lift1 x) = ((lift1 (Phi1_c μ x)).1, (Φ1 μ (lift1 x)).2 0 • (lift1 (Phi1_c μ x)).2) := by
        set w : F1PhasePt := Φ1 μ (lift1 x)
        have hpc : Phi1_c μ x = p9ToH2Pt (f1PhaseToContact w) := rfl
        rw [hpc]
        refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt, p9ToH2Pt, f1PhaseToContact, mul_div_cancel₀ _ hne])
      have hinv := ((hPhase μ (hΩc_sub hμ)).1 (lift1 x) (hlift1_mem x (Metric.ball_subset_ball hrc_le hx))).1
        (hLift_maps μ hμ x hx).1
      have hhom := ((hPhase μ (hΩc_sub hμ)).2.1 (lift1 (Phi1_c μ x))
        (hlift1_mem _ (Metric.ball_subset_ball hrc_le hfx)) ((Φ1 μ (lift1 x)).2 0) hne).2
      have h2 : Φ1Inv μ (Φ1 μ (lift1 x)) = ((Φ1Inv μ (lift1 (Phi1_c μ x))).1,
          (Φ1 μ (lift1 x)).2 0 • (Φ1Inv μ (lift1 (Phi1_c μ x))).2) := by
        conv_lhs => rw [h1]; exact hhom
      rw [hinv] at h2
      have hpi_eq := congrArg (fun q => p9ToH2Pt (f1PhaseToContact q)) h2.symm
      rw [h2_phaseToContact_scale _ hne] at hpi_eq
      simpa [Phi1Inv_c, lift1, h2_phaseToContact_contactToPhase _ one_ne_zero, h2_p9ToH2Pt_h2ToP9Pt] using hpi_eq
    · intro hfx
      have hne : (Φ1Inv μ (lift1 x)).2 0 ≠ 0 := (hLift_maps μ hμ x hx).2.1
      have h1 : Φ1Inv μ (lift1 x) = ((lift1 (Phi1Inv_c μ x)).1, (Φ1Inv μ (lift1 x)).2 0 • (lift1 (Phi1Inv_c μ x)).2) := by
        set w : F1PhasePt := Φ1Inv μ (lift1 x)
        have hpc : Phi1Inv_c μ x = p9ToH2Pt (f1PhaseToContact w) := rfl
        rw [hpc]
        refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> simp [lift1, f1ContactToPhase, h2ToP9Pt, p9ToH2Pt, f1PhaseToContact, mul_div_cancel₀ _ hne])
      have hinv := ((hPhase μ (hΩc_sub hμ)).1 (lift1 x) (hlift1_mem x (Metric.ball_subset_ball hrc_le hx))).2
        (hLift_maps μ hμ x hx).2
      have hhom := ((hPhase μ (hΩc_sub hμ)).2.1 (lift1 (Phi1Inv_c μ x))
        (hlift1_mem _ (Metric.ball_subset_ball hrc_le hfx)) ((Φ1Inv μ (lift1 x)).2 0) hne).1
      have h2 : Φ1 μ (Φ1Inv μ (lift1 x)) = ((Φ1 μ (lift1 (Phi1Inv_c μ x))).1,
          (Φ1Inv μ (lift1 x)).2 0 • (Φ1 μ (lift1 (Phi1Inv_c μ x))).2) := by
        conv_lhs => rw [h1]; exact hhom
      rw [hinv] at h2
      have hpi_eq := congrArg (fun q => p9ToH2Pt (f1PhaseToContact q)) h2.symm
      rw [h2_phaseToContact_scale _ hne] at hpi_eq
      simpa [Phi1_c, lift1, h2_phaseToContact_contactToPhase _ one_ne_zero, h2_p9ToH2Pt_h2ToP9Pt] using hpi_eq
  exact ⟨Ω_c, r_c, Phi1_c, Phi1Inv_c, mu1, hOΩc, hμ0c, hΩc_sub, hrc_pos, hrc_le,
    hPhi1c_ana, hPhi1Invc_ana, hmu1_ana, hmu1_ne, hPhi1c_0, hPhi1c_L0, hPhi1c_cont, hΦ1_eq_symp, hPhi1c_inv⟩

/-- Helper 1b: Symmetric shear matrix `Cmat` and weighted-leading-identity remainders `R`, `RInv`. -/
private lemma h4b2b_shear_remainder
    (hH2 : T_h_2_contact_factor_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_1 Ω_c : Set E_μ} {r0 r_c : ℝ}
    {χ1 χ1Inv : E_μ → H3ModQ → H3ModQ} {lam1 J1 : E_μ → H3ModQ → ℂ}
    {Phi1_c Phi1Inv_c : E_μ → H2ContactPt → H2ContactPt} {mu1 : E_μ → H2ContactPt → ℂ}
    (hOΩc : IsOpen Ω_c) (hΩc_sub : Ω_c ⊆ Ω_1) (hr0 : 0 < r0) (hrc_pos : 0 < r_c)
    (hχ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (hNorm0 : ∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1)
    (hPhi1c_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hPhi1Invc_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1Inv_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hmu1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => mu1 p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hPhi1c_0 : ∀ μ ∈ Ω_c, Phi1_c μ 0 = 0 ∧ Phi1Inv_c μ 0 = 0 ∧ mu1 μ 0 = 1)
    (hPhi1c_L0 : ∀ μ ∈ Ω_c, ∀ q ∈ Metric.ball (0 : H3ModQ) r_c,
      Phi1_c μ (0, q, 0) = (0, χ1 μ q, 0) ∧ mu1 μ (0, q, 0) = (lam1 μ q)⁻¹ ∧
      Phi1Inv_c μ (0, q, 0) = (0, χ1Inv μ q, 0))
    (hPhi1c_cont : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
      h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) = mu1 μ x * h2Alpha x v)
    (hPhi1c_inv : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c,
      (Phi1_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1Inv_c μ (Phi1_c μ x) = x) ∧
      (Phi1Inv_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1_c μ (Phi1Inv_c μ x) = x)) :
    ∃ (Cmat : E_μ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => Cmat μ i j) Ω_c) ∧
      ∀ μ ∈ Ω_c, Cmat μ 0 1 = Cmat μ 1 0 ∧
        h2HasWeightedLeadingId (fun x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)) ∧
        h2HasWeightedLeadingId (fun x => Phi1Inv_c μ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x)) := by
  -- Step 2: Symmetric shear matrix C(μ), remainder R(μ) = S_{-C(μ)} ∘ Phi1_c(μ), RInv(μ) = Phi1Inv_c(μ) ∘ S_{C(μ)}.
  let Cmat : E_μ → Matrix (Fin 2) (Fin 2) ℂ := fun μ i j =>
    fderiv ℂ (fun x : H2ContactPt => (Phi1_c μ x).2.1 i) 0 (0, 0, Pi.single j 1)
  have hCmat_ana : ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => Cmat μ i j) Ω_c := fun i j μ hμ => by
    have hcomp_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => (Phi1_c p.1 p.2).2.1 i)
        (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) := fun p hp =>
      ((((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
        (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp (hPhi1c_ana p hp)
    have hdir := DirectionalDerivatives.analyticAt_directional
      (hcomp_ana (μ, 0) ⟨hμ, by simp [hrc_pos]⟩) ((0 : E_μ), (0, 0, Pi.single j 1))
    have hcomp_μ := AnalyticAt.comp (f := fun ν : E_μ => (ν, (0 : H2ContactPt))) hdir
      (h2_analyticAt_prod analyticAt_id analyticAt_const)
    have hev : (fun ν : E_μ => fderiv ℂ (fun p : E_μ × H2ContactPt => (Phi1_c p.1 p.2).2.1 i) (ν, 0) (0, (0, 0, Pi.single j 1))) =ᶠ[𝓝 μ]
        fun ν => Cmat ν i j :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_c, hOΩc.mem_nhds hμ, fun ν hν =>
        (h2_fderiv_mk_right (hcomp_ana (ν, 0) ⟨hν, by simp [hrc_pos]⟩).differentiableAt (0, 0, Pi.single j 1)).symm⟩
    exact hcomp_μ.congr hev
  let R : E_μ → H2ContactPt → H2ContactPt := fun μ x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)
  let RInv : E_μ → H2ContactPt → H2ContactPt := fun μ x => Phi1Inv_c μ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x)
  have hC_sym_and_R_id : ∀ μ ∈ Ω_c, Cmat μ 0 1 = Cmat μ 1 0 ∧
      h2HasWeightedLeadingId (R μ) ∧ h2HasWeightedLeadingId (RInv μ) := by
    intro μ hμ
    have hΦc_a : AnalyticAt ℂ (Phi1_c μ) 0 :=
      AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hPhi1c_ana (μ, 0) ⟨hμ, by simp [hrc_pos]⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id)
    have hΦInvc_a : AnalyticAt ℂ (Phi1Inv_c μ) 0 :=
      AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hPhi1Invc_ana (μ, 0) ⟨hμ, by simp [hrc_pos]⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id)
    have hmu_a : AnalyticAt ℂ (mu1 μ) 0 :=
      AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hmu1_ana (μ, 0) ⟨hμ, by simp [hrc_pos]⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id)
    obtain ⟨L0, R0, hL0_csp, hR0_id, hEq0, _⟩ :=
      hH2.2.2.1 (Phi1_c μ) (mu1 μ) hΦc_a hmu_a (by rw [(hPhi1c_0 μ hμ).2.2]; exact one_ne_zero)
        (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 r_c, Metric.isOpen_ball.mem_nhds (by simp [hrc_pos]),
          fun x hx => hPhi1c_cont μ hμ x hx⟩)
    rw [(hPhi1c_0 μ hμ).2.2] at hL0_csp hEq0
    have hfd_Phi2 : ∀ u : (Fin 2 → ℂ) × (Fin 2 → ℂ),
        fderiv ℂ (fun x => (Phi1_c μ x).2) 0 (0, u) = h2FromSymp (L0.mulVec (h2ToSymp u)) := fun u => by
      let hLin : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w => h2FromSymp (L0.mulVec (h2ToSymp w))
            map_add' := fun w1 w2 => by
              refine Prod.ext (funext fun i => by fin_cases i <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)
                (funext fun i => by fin_cases i <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)
            map_smul' := fun c w => by
              refine Prod.ext (funext fun i => by fin_cases i <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)
                (funext fun i => by fin_cases i <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring) }
      have hEv2 : (fun x => (Phi1_c μ x).2) =ᶠ[𝓝 (0 : H2ContactPt)]
          (hLin ∘ fun x => (R0 x).2) :=
        hEq0.mono fun x hx => by
          dsimp only [Function.comp_apply, hLin, LinearMap.coe_toContinuousLinearMap']
          rw [hx, (hPhi1c_0 μ hμ).1]; simp [h2ContactTrans, h2WeightedLeading]
      have hR0_d2 : HasFDerivAt (fun x => (R0 x).2) (fderiv ℂ (fun x => (R0 x).2) 0) 0 :=
        ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp 0
          hR0_id.1.differentiableAt.hasFDerivAt).differentiableAt.hasFDerivAt
      have hcomp := (hLin.hasFDerivAt.comp 0 hR0_d2).congr_of_eventuallyEq hEv2
      have h1 := congrArg (fun L : H2ContactPt →L[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ)) => L (0, u)) hcomp.fderiv
      simpa [hLin, hR0_id.2.2.1 u] using h1
    have hL0_col01 : ∀ j : Fin 2, L0.mulVec (h2ToSymp (Pi.single j 1, 0)) = h2ToSymp (Pi.single j 1, 0) := fun j => by
      have h1 := hfd_Phi2 (Pi.single j 1, 0)
      have hχ_ev : (fun q : H3ModQ => (Phi1_c μ (0, q, 0)).2) =ᶠ[𝓝 (0 : H3ModQ)] fun q => (χ1 μ q, 0) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_c, Metric.isOpen_ball.mem_nhds (by simp [hrc_pos]),
          fun q hq => by dsimp only; rw [(hPhi1c_L0 μ hμ q hq).1]⟩
      let embQ : H3ModQ →L[ℂ] H2ContactPt := (0 : H3ModQ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ H3ModQ).prod 0)
      have hd_lhs : HasFDerivAt (fun q : H3ModQ => (Phi1_c μ (0, q, 0)).2)
          ((fderiv ℂ (fun x => (Phi1_c μ x).2) 0).comp embQ) 0 := by
        have h2 : HasFDerivAt (fun x => (Phi1_c μ x).2) (fderiv ℂ (fun x => (Phi1_c μ x).2) 0) (embQ 0) := by
          rw [map_zero embQ]
          exact ((ContinuousLinearMap.snd ℂ ℂ _).hasFDerivAt.comp 0 hΦc_a.differentiableAt.hasFDerivAt).differentiableAt.hasFDerivAt
        exact h2.comp (0 : H3ModQ) embQ.hasFDerivAt
      have hχa : AnalyticAt ℂ (χ1 μ) 0 :=
        AnalyticAt.comp (f := fun q : H3ModQ => (μ, q)) (hχ1_ana (μ, 0) ⟨hΩc_sub hμ, by simp [hr0]⟩)
          (h2_analyticAt_prod analyticAt_const analyticAt_id)
      have hd_rhs : HasFDerivAt (fun q : H3ModQ => (χ1 μ q, (0 : Fin 2 → ℂ)))
          ((fderiv ℂ (χ1 μ) 0).prod 0) 0 :=
        hχa.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const _ _)
      have hEq_fd := congrArg (fun L : H3ModQ →L[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ)) => L (Pi.single j 1))
        (hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hχ_ev))
      have hJac := (hNorm0 μ (hΩc_sub hμ)).2.1
      have hχd : fderiv ℂ (χ1 μ) 0 (Pi.single j 1) = Pi.single j 1 := by
        ext i
        have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hJac
        have hcomp_i := congrArg (fun L : H3ModQ →L[ℂ] ℂ => L (Pi.single j 1))
          (((ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp 0 hχa.differentiableAt.hasFDerivAt).fderiv)
        simpa [g2JacQ, Matrix.one_apply, Pi.single_apply, eq_comm] using hcomp_i.symm.trans hi
      have h2 : h2FromSymp (L0.mulVec (h2ToSymp (Pi.single j 1, 0))) = (Pi.single j 1, 0) := by
        rw [← h1]; simpa [embQ, hχd] using hEq_fd
      have h3 := congrArg h2ToSymp h2
      ext a; have ha := congrFun h3 a; fin_cases a <;> simpa [h2ToSymp, h2FromSymp] using ha
    have hL0_c0 : ∀ i : Fin 4, L0 i 0 = if i = 0 then 1 else 0 := fun i => by
      have h := congrFun (hL0_col01 0) i
      fin_cases i <;> simpa [h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hL0_c1 : ∀ i : Fin 4, L0 i 1 = if i = 1 then 1 else 0 := fun i => by
      have h := congrFun (hL0_col01 1) i
      fin_cases i <;> simpa [h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hsp := hL0_csp.2
    have hL22 : L0 2 2 = 1 := by
      have h := congrArg (fun M => M 0 2) hsp
      simp [Matrix.mul_apply, h2J4, Fin.sum_univ_four, hL0_c0] at h; exact h
    have hL23 : L0 2 3 = 0 := by
      have h := congrArg (fun M => M 0 3) hsp
      simp [Matrix.mul_apply, h2J4, Fin.sum_univ_four, hL0_c0] at h; exact h
    have hL32 : L0 3 2 = 0 := by
      have h := congrArg (fun M => M 1 2) hsp
      simp [Matrix.mul_apply, h2J4, Fin.sum_univ_four, hL0_c1] at h; exact h
    have hL33 : L0 3 3 = 1 := by
      have h := congrArg (fun M => M 1 3) hsp
      simp [Matrix.mul_apply, h2J4, Fin.sum_univ_four, hL0_c1] at h; exact h
    have hL_sym : L0 0 3 = L0 1 2 := by
      have h := congrArg (fun M => M 2 3) hsp
      simp [Matrix.mul_apply, h2J4, Fin.sum_univ_four, hL22, hL23, hL32, hL33] at h
      linear_combination h
    have hL_C : ∀ i j : Fin 2, L0 (i.castLE (by omega)) (j.natAdd 2) = Cmat μ i j := fun i j => by
      have h1 := hfd_Phi2 (0, Pi.single j 1)
      have h2 := congrArg (fun L : H2ContactPt →L[ℂ] ℂ => L (0, 0, Pi.single j 1))
        ((((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).hasFDerivAt.comp 0
          ((ContinuousLinearMap.snd ℂ ℂ _).hasFDerivAt.comp 0 hΦc_a.differentiableAt.hasFDerivAt).differentiableAt.hasFDerivAt).fderiv)
      have h3 : Cmat μ i j = (fderiv ℂ (fun x => (Phi1_c μ x).2) 0 (0, 0, Pi.single j 1)).1 i := h2
      rw [h3, h1]
      fin_cases i <;> fin_cases j <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hCsym : Cmat μ 0 1 = Cmat μ 1 0 := by
      rw [← hL_C 0 1, ← hL_C 1 0]; exact hL_sym
    have hL0_eq : L0 = h4b2bShearMat 1 (Cmat μ) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [h4b2bShearMat] using hL0_c0 0
      · simpa [h4b2bShearMat] using hL0_c1 0
      · simpa [h4b2bShearMat] using hL_C 0 0
      · simpa [h4b2bShearMat] using hL_C 0 1
      · simpa [h4b2bShearMat] using hL0_c0 1
      · simpa [h4b2bShearMat] using hL0_c1 1
      · simpa [h4b2bShearMat] using hL_C 1 0
      · simpa [h4b2bShearMat] using hL_C 1 1
      · simpa [h4b2bShearMat] using hL0_c0 2
      · simpa [h4b2bShearMat] using hL0_c1 2
      · simpa [h4b2bShearMat] using hL22
      · simpa [h4b2bShearMat] using hL23
      · simpa [h4b2bShearMat] using hL0_c0 3
      · simpa [h4b2bShearMat] using hL0_c1 3
      · simpa [h4b2bShearMat] using hL32
      · simpa [h4b2bShearMat] using hL33
    have hR_ev : R μ =ᶠ[𝓝 (0 : H2ContactPt)] R0 := hEq0.mono fun x hx => by
      have hS := (hH2.2.1 1 L0 hL0_csp).2.2.2.2.2.2.2 (R0 x)
      dsimp only [R]
      rw [hx, (hPhi1c_0 μ hμ).1, hL0_eq, ← h4b2bShearMat_inv_eq 1 (Cmat μ), ← hL0_eq]
      have hT0 : h2ContactTrans 0 (h2WeightedLeading 1 L0 (R0 x)) = h2WeightedLeading 1 L0 (R0 x) := by
        refine Prod.ext (by simp [h2ContactTrans]) (Prod.ext (funext fun _ => by simp [h2ContactTrans])
          (funext fun _ => by simp [h2ContactTrans]))
      rw [hT0]; simpa using hS.1
    have hR_id : h2HasWeightedLeadingId (R μ) := by
      refine ⟨hR0_id.1.congr hR_ev.symm, hR_ev.self_of_nhds.trans hR0_id.2.1, fun u => ?_, ?_, fun u => ?_, fun u => ?_⟩
      · have hev2 : (fun x => (R μ x).2) =ᶠ[𝓝 (0 : H2ContactPt)] fun x => (R0 x).2 := hR_ev.mono fun x hx => congrArg Prod.snd hx
        rw [hev2.fderiv_eq]; exact hR0_id.2.2.1 u
      · have hev1 : (fun x => (R μ x).1) =ᶠ[𝓝 (0 : H2ContactPt)] fun x => (R0 x).1 := hR_ev.mono fun x hx => congrArg Prod.fst hx
        rw [hev1.fderiv_eq]; exact hR0_id.2.2.2.1
      · have hev1 : (fun x => (R μ x).1) =ᶠ[𝓝 (0 : H2ContactPt)] fun x => (R0 x).1 := hR_ev.mono fun x hx => congrArg Prod.fst hx
        rw [hev1.fderiv_eq]; exact hR0_id.2.2.2.2.1 u
      · have hev_s : (fun s : ℂ => (R μ (0, fun i => s * u.1 i, fun i => s * u.2 i)).1) =ᶠ[𝓝 (0 : ℂ)]
            fun s => (R0 (0, fun i => s * u.1 i, fun i => s * u.2 i)).1 := by
          have hcont : ContinuousAt (fun s : ℂ => ((0 : ℂ), fun i => s * u.1 i, fun i => s * u.2 i)) 0 :=
            continuousAt_const.prodMk ((continuousAt_pi.mpr fun _ => continuousAt_id.mul continuousAt_const).prodMk
              (continuousAt_pi.mpr fun _ => continuousAt_id.mul continuousAt_const))
          have h0eq : ((0 : ℂ), (fun _ : Fin 2 => (0 : ℂ)), (fun _ : Fin 2 => (0 : ℂ))) = (0 : H2ContactPt) := rfl
          have hmem : {x : H2ContactPt | R μ x = R0 x} ∈ 𝓝 (0 : H2ContactPt) := hR_ev
          filter_upwards [hcont.preimage_mem_nhds (by simpa [h0eq] using hmem)] with s hs
          exact congrArg Prod.fst hs
        rw [hev_s.iteratedDeriv_eq 2]; exact hR0_id.2.2.2.2.2 u
    have hRInv_a : AnalyticAt ℂ (RInv μ) 0 := by
      have hS_a : AnalyticAt ℂ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ))) 0 :=
        h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun _ => h4b2bShearMat 1 (Cmat μ))
          analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id
      have hS0 : h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) 0 = 0 :=
        (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 hCsym)).2.2.2.1
      exact AnalyticAt.comp (g := Phi1Inv_c μ) (f := h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)))
        (by rwa [hS0]) hS_a
    have hRInv0 : RInv μ 0 = 0 := by
      dsimp only [RInv]
      rw [(hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 hCsym)).2.2.2.1, (hPhi1c_0 μ hμ).2.1]
    have hR_inv_ev : ∀ᶠ x in 𝓝 (0 : H2ContactPt), RInv μ (R μ x) = x ∧ R μ (RInv μ x) = x := by
      have hS_cont : ContinuousAt (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ))) 0 :=
        (h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun _ => h4b2bShearMat 1 (Cmat μ))
          analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id).continuousAt
      have hS0 : h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) 0 = 0 :=
        (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 hCsym)).2.2.2.1
      have hB := Metric.isOpen_ball.mem_nhds (by simp [hrc_pos] : (0 : H2ContactPt) ∈ Metric.ball 0 r_c)
      have hcomp_c : ContinuousAt (Phi1Inv_c μ ∘ h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ))) (0 : H2ContactPt) :=
        ContinuousAt.comp (by rw [hS0]; exact hΦInvc_a.continuousAt) hS_cont
      filter_upwards [hB,
        hΦc_a.continuousAt.preimage_mem_nhds (by rw [(hPhi1c_0 μ hμ).1]; exact hB),
        hS_cont.preimage_mem_nhds (by rw [hS0]; exact hB),
        hcomp_c.preimage_mem_nhds
          (by dsimp only [Function.comp_apply]; rw [hS0, (hPhi1c_0 μ hμ).2.1]; exact hB)] with x hx hfx hSx hISx
      have hSp := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 hCsym)).2.2.2.2.2.2.2
      rw [h4b2bShearMat_inv_eq 1 (Cmat μ), inv_one] at hSp
      refine ⟨?_, ?_⟩
      · dsimp only [RInv, R]; rw [(hSp (Phi1_c μ x)).2]; exact (hPhi1c_inv μ hμ x hx).1 hfx
      · dsimp only [R, RInv]; rw [(hPhi1c_inv μ hμ _ hSx).2 hISx]; exact (hSp x).1
    have hR_cont_ev : ∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
        h2Alpha (R μ x) (fderiv ℂ (R μ) x v) = mu1 μ x * h2Alpha x v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by simp [hrc_pos] : (0 : H2ContactPt) ∈ Metric.ball 0 r_c)] with x hx v
      have hΦx : HasFDerivAt (Phi1_c μ) (fderiv ℂ (Phi1_c μ) x) x :=
        (AnalyticAt.comp (f := fun y : H2ContactPt => (μ, y)) (hPhi1c_ana (μ, x) ⟨hμ, hx⟩)
          (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
      have hSx : HasFDerivAt (h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)))
          (fderiv ℂ (h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ))) (Phi1_c μ x)) (Phi1_c μ x) :=
        (h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun _ => h4b2bShearMat (-1) (Cmat μ))
          analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id).differentiableAt.hasFDerivAt
      have hfd := (hSx.comp x hΦx).fderiv
      have hSc := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 (-1) hCsym)).2.2.2.2.1 (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v)
      rw [show fderiv ℂ (R μ) x v = fderiv ℂ (h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ))) (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) from
        congrArg (fun L => L v) hfd]
      dsimp only [R]; rw [hSc, one_mul, hPhi1c_cont μ hμ x hx v]
    have h2d := hH2.2.2.2.2.1 (R μ) (RInv μ) (mu1 μ) 2 (by norm_num) hR_id hRInv_a hRInv0 hR_inv_ev hmu_a
      (hPhi1c_0 μ hμ).2.2 hR_cont_ev
    exact ⟨hCsym, hR_id, h2d.1⟩
  exact ⟨Cmat, hCmat_ana, hC_sym_and_R_id⟩

/-- Helper 1c-i: Contact-form transformation law along the weighted path `φ_tot`. -/
private lemma h4b2b_weighted_path_contact_law
    (hH2 : T_h_2_contact_factor_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_c Ω_e Ω_f : Set E_μ} {r_c r_e r_wp r_f : ℝ}
    {Phi1_c : E_μ → H2ContactPt → H2ContactPt} {mu1 : E_μ → H2ContactPt → ℂ}
    {Cmat : E_μ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΩf_e : Ω_f ⊆ Ω_e) (hΩf_c : Ω_f ⊆ Ω_c)
    (hre_le_c : r_e ≤ r_c) (hrf_le_wp : r_f ≤ r_wp)
    (hPhi1c_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hPhi1c_0 : ∀ μ ∈ Ω_c, mu1 μ 0 = 1)
    (hPhi1c_cont : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
      h2Alpha (Phi1_c μ x) (fderiv ℂ (Phi1_c μ) x v) = mu1 μ x * h2Alpha x v)
    (hCsym : ∀ μ ∈ Ω_c, Cmat μ 0 1 = Cmat μ 1 0)
    (hR_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt =>
      h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat p.1)) (Phi1_c p.1 p.2)) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hwp_maps : ∀ p ∈ Metric.ball (0 : ℂ) 2 ×ˢ Ω_e ×ˢ Metric.ball (0 : H2ContactPt) r_wp,
      h2WeightDil p.1 p.2.2 ∈ Metric.ball (0 : H2ContactPt) r_e)
    (hwp_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt =>
      h2WeightedPath (fun x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat p.2.1)) (Phi1_c p.2.1 x)) p.1 p.2.2)
      (Metric.ball (0 : ℂ) 2 ×ˢ Ω_e ×ˢ Metric.ball (0 : H2ContactPt) r_wp)) :
    ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f, ∀ v : H2ContactPt,
      let R := fun x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)
      let φ := fun x => h2WeightedLeading 1 (h4b2bShearMat t (Cmat μ)) (h2WeightedPath R t x)
      h2Alpha (φ x) (fderiv ℂ φ x v) = mu1 μ (h2WeightDil t x) * h2Alpha x v := by
  intro t ht μ hμ x hx v R φ
  have hB74_sub2 : Metric.ball (0 : ℂ) (7 / 4) ⊆ Metric.ball (0 : ℂ) 2 := Metric.ball_subset_ball (by norm_num)
  have hdil0 : h2WeightDil 0 x = 0 :=
    Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hR_cont : h2Alpha (h2WeightedPath R t x) (fderiv ℂ (fun y => h2WeightedPath R t y) x v) =
      mu1 μ (h2WeightDil t x) * h2Alpha x v := by
    by_cases ht0 : t = 0
    · subst ht0
      have hfun : (fun y => h2WeightedPath R 0 y) = id := funext fun y => by simp [h2WeightedPath]
      rw [hfun, fderiv_id, ContinuousLinearMap.id_apply]; simp [h2WeightedPath, hdil0, hPhi1c_0 μ (hΩf_c hμ)]
    · let Dt : H2ContactPt →L[ℂ] H2ContactPt :=
        (t ^ 2 • ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).prod
          ((t • (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ _)).prod
           (t • (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ _)))
      let Dti : H2ContactPt →L[ℂ] H2ContactPt :=
        ((t⁻¹) ^ 2 • ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).prod
          ((t⁻¹ • (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ _)).prod
           (t⁻¹ • (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ _)))
      have hDt : ∀ y, Dt y = h2WeightDil t y := fun y => Prod.ext rfl (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
      have hDti : ∀ y, Dti y = h2WeightDil t⁻¹ y := fun y => Prod.ext rfl (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
      have hty : h2WeightDil t x ∈ Metric.ball (0 : H2ContactPt) r_e :=
        hwp_maps (t, μ, x) ⟨hB74_sub2 ht, hΩf_e hμ, Metric.ball_subset_ball hrf_le_wp hx⟩
      have hR_at : HasFDerivAt R (fderiv ℂ R (Dt x)) (Dt x) :=
        (AnalyticAt.comp (f := fun y : H2ContactPt => (μ, y))
          (hR_ana (μ, Dt x) ⟨hΩf_c hμ, Metric.ball_subset_ball hre_le_c (by rwa [hDt])⟩)
          (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
      have hcomp_eq : (fun y : H2ContactPt => h2WeightedPath R t y) = Dti ∘ R ∘ Dt :=
        funext fun y => by simp only [Function.comp_apply, h2WeightedPath, ht0, ↓reduceIte, hDt, hDti]
      have hfd : fderiv ℂ (fun y => h2WeightedPath R t y) x = Dti.comp ((fderiv ℂ R (Dt x)).comp Dt) := by
        rw [hcomp_eq]; exact (Dti.hasFDerivAt.comp x (hR_at.comp x Dt.hasFDerivAt)).fderiv
      have hR_alpha : h2Alpha (R (Dt x)) (fderiv ℂ R (Dt x) (Dt v)) = mu1 μ (Dt x) * h2Alpha (Dt x) (Dt v) := by
        have hΦd : HasFDerivAt (Phi1_c μ) (fderiv ℂ (Phi1_c μ) (Dt x)) (Dt x) :=
          (AnalyticAt.comp (f := fun y : H2ContactPt => (μ, y))
            (hPhi1c_ana (μ, Dt x) ⟨hΩf_c hμ, Metric.ball_subset_ball hre_le_c (by rwa [hDt])⟩)
            (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
        have hSd : HasFDerivAt (h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)))
            (fderiv ℂ (h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ))) (Phi1_c μ (Dt x))) (Phi1_c μ (Dt x)) :=
          (h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun _ => h4b2bShearMat (-1) (Cmat μ))
            analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id).differentiableAt.hasFDerivAt
        have hSc := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 (-1) (hCsym μ (hΩf_c hμ)))).2.2.2.2.1
          (Phi1_c μ (Dt x)) (fderiv ℂ (Phi1_c μ) (Dt x) (Dt v))
        rw [show fderiv ℂ R (Dt x) (Dt v) = fderiv ℂ (h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ))) (Phi1_c μ (Dt x))
            (fderiv ℂ (Phi1_c μ) (Dt x) (Dt v)) from congrArg (fun L => L (Dt v)) (hSd.comp (Dt x) hΦd).fderiv]
        dsimp only [R]; rw [hSc, one_mul, hPhi1c_cont μ (hΩf_c hμ) (Dt x) (Metric.ball_subset_ball hre_le_c (by rwa [hDt])) (Dt v)]
      have hAlpha_dil : ∀ (s : ℂ) (a b : H2ContactPt), h2Alpha (h2WeightDil s a) (h2WeightDil s b) = s ^ 2 * h2Alpha a b :=
        fun s a b => by simp [h2Alpha, h2WeightDil]; ring
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp only [h2WeightedPath, ht0, ↓reduceIte, hDti]
      rw [hAlpha_dil t⁻¹, ← hDt x, hR_alpha, hDt x, hDt v, hAlpha_dil t]; field_simp [ht0]
  have hRt_at : HasFDerivAt (fun y : H2ContactPt => h2WeightedPath R t y)
      (fderiv ℂ (fun y : H2ContactPt => h2WeightedPath R t y) x) x :=
    (AnalyticAt.comp (f := fun y : H2ContactPt => (t, μ, y))
      (hwp_ana (t, μ, x) ⟨hB74_sub2 ht, hΩf_e hμ, Metric.ball_subset_ball hrf_le_wp hx⟩)
      (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hSt_at : HasFDerivAt (h2WeightedLeading 1 (h4b2bShearMat t (Cmat μ)))
      (fderiv ℂ (h2WeightedLeading 1 (h4b2bShearMat t (Cmat μ))) (h2WeightedPath R t x)) (h2WeightedPath R t x) :=
    (h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun _ => h4b2bShearMat t (Cmat μ))
      analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id).differentiableAt.hasFDerivAt
  have hSc := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 t (hCsym μ (hΩf_c hμ)))).2.2.2.2.1
    (h2WeightedPath R t x) (fderiv ℂ (fun y => h2WeightedPath R t y) x v)
  rw [show fderiv ℂ φ x v = fderiv ℂ (h2WeightedLeading 1 (h4b2bShearMat t (Cmat μ))) (h2WeightedPath R t x)
      (fderiv ℂ (fun y => h2WeightedPath R t y) x v) from congrArg (fun L => L v) (hSt_at.comp x hRt_at).fderiv]
  dsimp only [φ]; rw [hSc, one_mul, hR_cont]

/-- Helper 1c-ii: `Λ_0`-preservation and Jacobian square-root law along the weighted path `φ_tot`. -/
private lemma h4b2b_weighted_path_L0
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_1 Ω_c Ω_e Ω_f : Set E_μ} {r0 r_c r_e r_wp r_f : ℝ}
    {χ1 χ1Inv : E_μ → H3ModQ → H3ModQ} {lam1 J1 : E_μ → H3ModQ → ℂ}
    {Phi1_c Phi1Inv_c : E_μ → H2ContactPt → H2ContactPt} {mu1 : E_μ → H2ContactPt → ℂ}
    {Cmat : E_μ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΩc_sub : Ω_c ⊆ Ω_1) (hΩf_e : Ω_f ⊆ Ω_e) (hΩf_c : Ω_f ⊆ Ω_c)
    (hrc_le : r_c ≤ r0) (hre_le_c : r_e ≤ r_c) (hrf_le_wp : r_f ≤ r_wp)
    (hχ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (hNorm0 : ∀ μ ∈ Ω_1, J1 μ 0 = 1)
    (hBase : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0, (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det)
    (hPhi1c_L0 : ∀ μ ∈ Ω_c, ∀ q ∈ Metric.ball (0 : H3ModQ) r_c,
      Phi1_c μ (0, q, 0) = (0, χ1 μ q, 0) ∧ mu1 μ (0, q, 0) = (lam1 μ q)⁻¹ ∧
      Phi1Inv_c μ (0, q, 0) = (0, χ1Inv μ q, 0))
    (hwp_maps : ∀ p ∈ Metric.ball (0 : ℂ) 2 ×ˢ Ω_e ×ˢ Metric.ball (0 : H2ContactPt) r_wp,
      h2WeightDil p.1 p.2.2 ∈ Metric.ball (0 : H2ContactPt) r_e) :
    ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ q ∈ Metric.ball (0 : G1Q) r_f,
      let R := fun x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)
      let RInv := fun x => Phi1Inv_c μ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x)
      let φ := fun s x => h2WeightedLeading 1 (h4b2bShearMat s (Cmat μ)) (h2WeightedPath R s x)
      let ψ := fun s x => h2WeightedPath RInv s (h2WeightedLeading 1 (h4b2bShearMat (-s) (Cmat μ)) x)
      t • q ∈ Metric.ball (0 : G1Q) r0 ∧
      φ t (0, q, 0) = (0, (φ t (0, q, 0)).2.1, 0) ∧
      ψ t (0, q, 0) = (0, (ψ t (0, q, 0)).2.1, 0) ∧
      mu1 μ (h2WeightDil t (0, q, 0)) = (lam1 μ (t • q))⁻¹ ∧
      (J1 μ (t • q)) ^ 2 = (g2JacQ (fun x => (φ t (0, x, 0)).2.1) q).det := by
  intro t ht μ hμ q hq R RInv φ ψ
  have hB74_sub2 : Metric.ball (0 : ℂ) (7 / 4) ⊆ Metric.ball (0 : ℂ) 2 := Metric.ball_subset_ball (by norm_num)
  have hΩf_1 : Ω_f ⊆ Ω_1 := hΩf_c.trans hΩc_sub
  have hEmbQ_norm : ∀ x : G1Q, ‖((0 : ℂ), x, (0 : G1Q))‖ = ‖x‖ := fun x => by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_left (norm_nonneg x), max_eq_right (norm_nonneg x)]
  have hEmbQ_ball : ∀ {r : ℝ} {x : G1Q}, x ∈ Metric.ball (0 : G1Q) r →
      ((0 : ℂ), x, (0 : G1Q)) ∈ Metric.ball (0 : H2ContactPt) r := fun {r} {x} hx => by
    simpa [Metric.mem_ball, dist_zero_right, hEmbQ_norm] using hx
  have hR_L0 : ∀ x ∈ Metric.ball (0 : G1Q) r_c, R (0, x, 0) = (0, χ1 μ x, 0) ∧ RInv (0, x, 0) = (0, χ1Inv μ x, 0) := fun x hx => by
    have hL := hPhi1c_L0 μ (hΩf_c hμ) x hx
    exact ⟨by simp [R, hL.1, h4b2bShearMat_L0], by simp [RInv, h4b2bShearMat_L0, hL.2.2]⟩
  have hdil : ∀ x : G1Q, h2WeightDil t (0, x, 0) = (0, t • x, 0) := fun x =>
    Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => rfl) (funext fun _ => by simp [h2WeightDil]))
  have htx_c : ∀ x ∈ Metric.ball (0 : G1Q) r_f, t • x ∈ Metric.ball (0 : G1Q) r_c := fun x hx => by
    have h1 := hwp_maps (t, μ, (0, x, 0)) ⟨hB74_sub2 ht, hΩf_e hμ, Metric.ball_subset_ball hrf_le_wp (hEmbQ_ball hx)⟩
    rw [hdil x, Metric.mem_ball, dist_zero_right, hEmbQ_norm] at h1
    simpa [Metric.mem_ball, dist_zero_right] using h1.trans_le hre_le_c
  have htq_c : t • q ∈ Metric.ball (0 : G1Q) r_c := htx_c q hq
  have htq_0 : t • q ∈ Metric.ball (0 : G1Q) r0 := Metric.ball_subset_ball hrc_le htq_c
  have hRt_L0 : ∀ x ∈ Metric.ball (0 : G1Q) r_f,
      h2WeightedPath R t (0, x, 0) = (0, (h2WeightedPath R t (0, x, 0)).2.1, 0) := fun x hx => by
    by_cases ht0 : t = 0
    · subst ht0; simp [h2WeightedPath]
    · simp only [h2WeightedPath, ht0, ↓reduceIte]
      rw [hdil x, (hR_L0 (t • x) (htx_c x hx)).1]; simp [h2WeightDil]; rfl
  have hRIt_L0 : h2WeightedPath RInv t (0, q, 0) = (0, (h2WeightedPath RInv t (0, q, 0)).2.1, 0) := by
    by_cases ht0 : t = 0
    · subst ht0; simp [h2WeightedPath]
    · simp only [h2WeightedPath, ht0, ↓reduceIte]
      rw [hdil q, (hR_L0 (t • q) htq_c).2]; simp [h2WeightDil]; rfl
  have hφ_eq_R : ∀ x ∈ Metric.ball (0 : G1Q) r_f, φ t (0, x, 0) = (0, (h2WeightedPath R t (0, x, 0)).2.1, 0) := fun x hx => by
    dsimp only [φ]; rw [hRt_L0 x hx, h4b2bShearMat_L0]
  have hψ_eq_RI : ψ t (0, q, 0) = (0, (h2WeightedPath RInv t (0, q, 0)).2.1, 0) := by
    dsimp only [ψ]; rw [h4b2bShearMat_L0, hRIt_L0]
  refine ⟨htq_0, by rw [hφ_eq_R q hq], by rw [hψ_eq_RI],
    by simp only [hdil q, (hPhi1c_L0 μ (hΩf_c hμ) (t • q) htq_c).2.1], ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hχ0 : (fun x : G1Q => (φ 0 (0, x, 0)).2.1) = id := funext fun x => by
      simp [φ, h2WeightedPath, h4b2bShearMat_zero]
    have hJac1 : g2JacQ (fun x : G1Q => (φ 0 (0, x, 0)).2.1) q = 1 := by
      ext i j; rw [hχ0]
      have hproj : HasFDerivAt (fun x : G1Q => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i) q :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt
      simp [g2JacQ, hproj.fderiv, Matrix.one_apply, Pi.single_apply]
    rw [hJac1, Matrix.det_one, zero_smul, hNorm0 μ (hΩf_1 hμ), one_pow]
  · have hJac_eq : g2JacQ (fun x : G1Q => (φ t (0, x, 0)).2.1) q = g2JacQ (χ1 μ) (t • q) := by
      ext i j
      have hev : (fun x : G1Q => (φ t (0, x, 0)).2.1 i) =ᶠ[𝓝 q] fun x => t⁻¹ * χ1 μ (t • x) i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 r_f, Metric.isOpen_ball.mem_nhds hq, fun x hx => by
          dsimp only; rw [hφ_eq_R x hx]
          simp only [h2WeightedPath, ht0, ↓reduceIte]
          rw [hdil x, (hR_L0 (t • x) (htx_c x hx)).1]; simp [h2WeightDil]⟩
      have hχ1a : DifferentiableAt ℂ (fun y : G1Q => χ1 μ y i) (t • q) :=
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp
          (AnalyticAt.comp (f := fun y : G1Q => (μ, y)) (hχ1_ana (μ, t • q) ⟨hΩf_1 hμ, htq_0⟩)
            (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt
      have hcomp := (hχ1a.hasFDerivAt.comp q ((t • ContinuousLinearMap.id ℂ G1Q).hasFDerivAt)).const_mul t⁻¹
      have h1 := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single j 1)) (hcomp.congr_of_eventuallyEq hev).fderiv
      simp only [g2JacQ, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at h1 ⊢
      rw [h1, inv_mul_cancel_left₀ ht0]
    rw [hJac_eq]; exact hBase μ (hΩf_1 hμ) (t • q) htq_0

/-- Helper 1c-iii: Entrywise analyticity of `h4b2bShearMat (f z) (C z)`. -/
private lemma h4b2b_shearMat_ana {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (C : E → Matrix (Fin 2) (Fin 2) ℂ) {x : E}
    (hf : AnalyticAt ℂ f x) (hC : ∀ a b : Fin 2, AnalyticAt ℂ (fun z => C z a b) x)
    (i j : Fin 4) : AnalyticAt ℂ (fun z => h4b2bShearMat (f z) (C z) i j) x := by
  fin_cases i <;> fin_cases j <;> simp only [h4b2bShearMat]
  all_goals first | exact analyticAt_const | exact hf.mul (hC _ _)

/-- Helper 1c-iv: Analyticity and mutual inverse domain `(Ω_e, r_e)` for remainders `R`, `RInv`. -/
private lemma h4b2b_remainder_mutual_inv
    (hH2 : T_h_2_contact_factor_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ]
    {Ω_c : Set E_μ} {μ0 : E_μ} {r_c : ℝ}
    {Phi1_c Phi1Inv_c : E_μ → H2ContactPt → H2ContactPt}
    {Cmat : E_μ → Matrix (Fin 2) (Fin 2) ℂ}
    (hOΩc : IsOpen Ω_c) (hμ0c : μ0 ∈ Ω_c) (hrc_pos : 0 < r_c)
    (hPhi1c_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hPhi1Invc_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => Phi1Inv_c p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c))
    (hPhi1c_0 : ∀ μ ∈ Ω_c, Phi1_c μ 0 = 0)
    (hPhi1c_inv : ∀ μ ∈ Ω_c, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_c,
      (Phi1_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1Inv_c μ (Phi1_c μ x) = x) ∧
      (Phi1Inv_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c → Phi1_c μ (Phi1Inv_c μ x) = x))
    (hCmat_ana : ∀ i j : Fin 2, AnalyticOnNhd ℂ (fun μ => Cmat μ i j) Ω_c)
    (hC_sym_and_R_id : ∀ μ ∈ Ω_c, Cmat μ 0 1 = Cmat μ 1 0 ∧
      h2HasWeightedLeadingId (fun x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)) ∧
      h2HasWeightedLeadingId (fun x => Phi1Inv_c μ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x))) :
    let R : E_μ → H2ContactPt → H2ContactPt := fun μ x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)
    let RInv : E_μ → H2ContactPt → H2ContactPt := fun μ x => Phi1Inv_c μ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x)
    AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => R p.1 p.2) (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
    ∃ (Ω_e : Set E_μ) (r_e : ℝ), IsOpen Ω_e ∧ μ0 ∈ Ω_e ∧ Ω_e ⊆ Ω_c ∧ 0 < r_e ∧ r_e ≤ r_c ∧
      AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => RInv p.1 p.2) (Ω_e ×ˢ Metric.ball (0 : H2ContactPt) r_e) ∧
      (∀ μ ∈ Ω_e, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_e, RInv μ (R μ x) = x ∧ R μ (RInv μ x) = x) := by
  intro R RInv
  have hR_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => R p.1 p.2)
      (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) := fun p hp =>
    h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun z : E_μ × H2ContactPt => h4b2bShearMat (-1) (Cmat z.1))
      analyticAt_const
      (fun i j => h4b2b_shearMat_ana (fun _ => -1) (fun z : E_μ × H2ContactPt => Cmat z.1)
        analyticAt_const (fun a b => AnalyticAt.comp (f := fun z : E_μ × H2ContactPt => z.1) (hCmat_ana a b p.1 hp.1) analyticAt_fst) i j)
      (hPhi1c_ana p hp)
  have hS1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat p.1)) p.2)
      (Ω_c ×ˢ Metric.ball (0 : H2ContactPt) r_c) := fun p hp =>
    h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun z : E_μ × H2ContactPt => h4b2bShearMat 1 (Cmat z.1))
      analyticAt_const
      (fun i j => h4b2b_shearMat_ana (fun _ => 1) (fun z : E_μ × H2ContactPt => Cmat z.1)
        analyticAt_const (fun a b => AnalyticAt.comp (f := fun z : E_μ × H2ContactPt => z.1) (hCmat_ana a b p.1 hp.1) analyticAt_fst) i j)
      analyticAt_snd
  have hS1_0 : h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ0)) 0 = 0 :=
    (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 (hC_sym_and_R_id μ0 hμ0c).1)).2.2.2.1
  have hR0_0 : R μ0 0 = 0 := (hC_sym_and_R_id μ0 hμ0c).2.1.2.1
  have hS1_pre := (hS1_ana (μ0, 0) ⟨hμ0c, Metric.mem_ball_self hrc_pos⟩).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [hS1_0]; exact Metric.mem_ball_self hrc_pos : h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ0)) 0 ∈ Metric.ball 0 r_c))
  have hΦc_pre := (hPhi1c_ana (μ0, 0) ⟨hμ0c, Metric.mem_ball_self hrc_pos⟩).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [hPhi1c_0 μ0 hμ0c]; exact Metric.mem_ball_self hrc_pos : Phi1_c μ0 0 ∈ Metric.ball 0 r_c))
  obtain ⟨δd, hδd_pos, hδd_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hOΩc.prod Metric.isOpen_ball).mem_nhds ⟨hμ0c, Metric.mem_ball_self hrc_pos⟩)
      (Filter.inter_mem hS1_pre hΦc_pre))
  let Ω_d : Set E_μ := Ω_c ∩ Metric.ball μ0 δd
  let r_d : ℝ := min δd r_c
  have hOΩd : IsOpen Ω_d := hOΩc.inter Metric.isOpen_ball
  have hμ0d : μ0 ∈ Ω_d := ⟨hμ0c, Metric.mem_ball_self hδd_pos⟩
  have hΩd_c : Ω_d ⊆ Ω_c := Set.inter_subset_left
  have hrd_pos : 0 < r_d := lt_min hδd_pos hrc_pos
  have hrd_le : r_d ≤ r_c := min_le_right _ _
  have hd_maps : ∀ μ ∈ Ω_d, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_d,
      h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x ∈ Metric.ball (0 : H2ContactPt) r_c ∧
      Phi1_c μ x ∈ Metric.ball (0 : H2ContactPt) r_c := fun μ hμ x hx => by
    have hd : dist (μ, x) (μ0, (0 : H2ContactPt)) < δd := by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hμ.2) ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
    exact (hδd_sub (Metric.mem_ball.mpr hd)).2
  have hRInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × H2ContactPt => RInv p.1 p.2)
      (Ω_d ×ˢ Metric.ball (0 : H2ContactPt) r_d) := fun p hp =>
    AnalyticAt.comp (f := fun z : E_μ × H2ContactPt => (z.1, h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat z.1)) z.2))
      (hPhi1Invc_ana (p.1, _) ⟨hΩd_c hp.1, (hd_maps p.1 hp.1 p.2 hp.2).1⟩)
      (h2_analyticAt_prod analyticAt_fst (hS1_ana p ⟨hΩd_c hp.1, Metric.ball_subset_ball hrd_le hp.2⟩))
  have hR_pre := (hR_ana (μ0, 0) ⟨hμ0c, Metric.mem_ball_self hrc_pos⟩).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [hR0_0]; exact Metric.mem_ball_self hrd_pos : R μ0 0 ∈ Metric.ball 0 r_d))
  have hRInv_0 : RInv μ0 0 = 0 := (hC_sym_and_R_id μ0 hμ0c).2.2.2.1
  have hRInv_pre := (hRInv_ana (μ0, 0) ⟨hμ0d, Metric.mem_ball_self hrd_pos⟩).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [hRInv_0]; exact Metric.mem_ball_self hrd_pos : RInv μ0 0 ∈ Metric.ball 0 r_d))
  have hRInv_pre_c := (hRInv_ana (μ0, 0) ⟨hμ0d, Metric.mem_ball_self hrd_pos⟩).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [hRInv_0]; exact Metric.mem_ball_self hrc_pos : RInv μ0 0 ∈ Metric.ball 0 r_c))
  obtain ⟨δe, hδe_pos, hδe_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hOΩd.prod Metric.isOpen_ball).mem_nhds ⟨hμ0d, Metric.mem_ball_self hrd_pos⟩)
      (Filter.inter_mem hR_pre (Filter.inter_mem hRInv_pre hRInv_pre_c)))
  let Ω_e : Set E_μ := Ω_d ∩ Metric.ball μ0 δe
  let r_e : ℝ := min δe r_d
  have hOΩe : IsOpen Ω_e := hOΩd.inter Metric.isOpen_ball
  have hμ0e : μ0 ∈ Ω_e := ⟨hμ0d, Metric.mem_ball_self hδe_pos⟩
  have hΩe_d : Ω_e ⊆ Ω_d := Set.inter_subset_left
  have hΩe_c : Ω_e ⊆ Ω_c := hΩe_d.trans hΩd_c
  have hre_pos : 0 < r_e := lt_min hδe_pos hrd_pos
  have hre_le_d : r_e ≤ r_d := min_le_right _ _
  have hre_le_c : r_e ≤ r_c := hre_le_d.trans hrd_le
  refine ⟨hR_ana, Ω_e, r_e, hOΩe, hμ0e, hΩe_c, hre_pos, hre_le_c,
    hRInv_ana.mono fun _ hp => ⟨hΩe_d hp.1, Metric.ball_subset_ball hre_le_d hp.2⟩, fun μ hμ x hx => ?_⟩
  have hd : dist (μ, x) (μ0, (0 : H2ContactPt)) < δe := by
    rw [Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hμ.2) ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  have hmem := (hδe_sub (Metric.mem_ball.mpr hd)).2
  have hSp := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 (hC_sym_and_R_id μ (hΩe_c hμ)).1)).2.2.2.2.2.2.2
  rw [h4b2bShearMat_inv_eq 1 (Cmat μ), inv_one] at hSp
  refine ⟨?_, ?_⟩
  · dsimp only [RInv, R]; rw [(hSp (Phi1_c μ x)).2]
    exact (hPhi1c_inv μ (hΩe_c hμ) x (Metric.ball_subset_ball hre_le_c hx)).1
      (hd_maps μ (hΩe_d hμ) x (Metric.ball_subset_ball hre_le_d hx)).2
  · dsimp only [R, RInv]
    rw [(hPhi1c_inv μ (hΩe_c hμ) _ (hd_maps μ (hΩe_d hμ) x (Metric.ball_subset_ball hre_le_d hx)).1).2 hmem.2.2]
    exact (hSp x).1

/-- Helper 1c: Weighted-path contact homotopy connecting `id` at `t = 0` to `Φ1` at `t = 1`
while preserving `Λ_0`. -/
private lemma h4b2b_contact_homotopy
    (hH2 : T_h_2_contact_factor_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_1 : Set E_μ} {μ0 : E_μ} {r0 : ℝ}
    {Φ1 Φ1Inv : E_μ → F1PhasePt → F1PhasePt}
    {χ1 χ1Inv : E_μ → H3ModQ → H3ModQ} {lam1 J1 : E_μ → H3ModQ → ℂ}
    (hOΩ1 : IsOpen Ω_1) (hμ0 : μ0 ∈ Ω_1) (hr0 : 0 < r0)
    (hΦ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hΦ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hχ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (hNorm0 : ∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1)
    (hBase : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
      lam1 μ q ≠ 0 ∧ J1 μ q ≠ 0 ∧ (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det ∧
      (χ1 μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1Inv μ (χ1 μ q) = q) ∧
      (χ1Inv μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1 μ (χ1Inv μ q) = q))
    (hPhase : ∀ μ ∈ Ω_1,
      (∀ pt ∈ h2ConicTube 0 r0,
        (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
        (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
        Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
        Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ Metric.ball (0 : H3ModQ) r0, ∀ t : ℂ, t ≠ 0 →
        Φ1 μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1 μ q 0, χ1 μ q 1], ![lam1 μ q * t, 0, 0]) ∧
        Φ1Inv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1Inv μ q 0, χ1Inv μ q 1], ![(lam1 μ (χ1Inv μ q))⁻¹ * t, 0, 0]))) :
    ∃ (Ω_f : Set E_μ) (r_f : ℝ)
      (φ_tot ψ_tot : ℂ → E_μ → H2ContactPt → H2ContactPt)
      (c_tot : ℂ → E_μ → H2ContactPt → ℂ),
      IsOpen Ω_f ∧ μ0 ∈ Ω_f ∧ Ω_f ⊆ Ω_1 ∧ 0 < r_f ∧ r_f ≤ r0 ∧
      AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => φ_tot p.1 p.2.1 p.2.2)
        (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => ψ_tot p.1 p.2.1 p.2.2)
        (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => c_tot p.1 p.2.1 p.2.2)
        (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f, c_tot t μ x ≠ 0) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, φ_tot t μ 0 = 0 ∧ ψ_tot t μ 0 = 0) ∧
      (∀ μ ∈ Ω_f, ∀ x : H2ContactPt, φ_tot 0 μ x = x ∧ ψ_tot 0 μ x = x) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
        ψ_tot t μ (φ_tot t μ x) = x ∧ φ_tot t μ (ψ_tot t μ x) = x) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
        ∀ v : H2ContactPt, h2Alpha (φ_tot t μ x) (fderiv ℂ (φ_tot t μ) x v) = c_tot t μ x * h2Alpha x v) ∧
      (∀ μ ∈ Ω_f, ∀ q ∈ h2ConicTube 0 r_f,
        f1ContactSymplect (fun y => h2ToP9Pt (φ_tot 1 μ (p9ToH2Pt y)))
          (fun y => c_tot 1 μ (p9ToH2Pt y)) q = Φ1 μ q) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ q ∈ Metric.ball (0 : G1Q) r_f,
        t • q ∈ Metric.ball (0 : G1Q) r0 ∧
        φ_tot t μ (0, q, 0) = (0, (φ_tot t μ (0, q, 0)).2.1, 0) ∧
        ψ_tot t μ (0, q, 0) = (0, (ψ_tot t μ (0, q, 0)).2.1, 0) ∧
        c_tot t μ (0, q, 0) = (lam1 μ (t • q))⁻¹ ∧
        (J1 μ (t • q)) ^ 2 = (g2JacQ (fun x => (φ_tot t μ (0, x, 0)).2.1) q).det) ∧
      (∀ μ ∈ Ω_f, ∀ q ∈ Metric.ball (0 : G1Q) r_f,
        φ_tot 1 μ (0, q, 0) = (0, χ1 μ q, 0) ∧ ψ_tot 1 μ (0, q, 0) = (0, χ1Inv μ q, 0)) := by
  obtain ⟨Ω_c, r_c, Phi1_c, Phi1Inv_c, mu1, hOΩc, hμ0c, hΩc_sub, hrc_pos, hrc_le,
    hPhi1c_ana, hPhi1Invc_ana, hmu1_ana, hmu1_ne, hPhi1c_0, hPhi1c_L0, hPhi1c_cont, hΦ1_eq_symp, hPhi1c_inv⟩ :=
    h4b2b_contact_reduction hOΩ1 hμ0 hr0 hΦ1_ana hΦ1Inv_ana hNorm0 hBase hPhase
  obtain ⟨Cmat, hCmat_ana, hC_sym_and_R_id⟩ :=
    h4b2b_shear_remainder hH2 hOΩc hΩc_sub hr0 hrc_pos hχ1_ana hNorm0 hPhi1c_ana hPhi1Invc_ana hmu1_ana
      hPhi1c_0 hPhi1c_L0 hPhi1c_cont hPhi1c_inv
  let R : E_μ → H2ContactPt → H2ContactPt := fun μ x => h2WeightedLeading 1 (h4b2bShearMat (-1) (Cmat μ)) (Phi1_c μ x)
  let RInv : E_μ → H2ContactPt → H2ContactPt := fun μ x => Phi1Inv_c μ (h2WeightedLeading 1 (h4b2bShearMat 1 (Cmat μ)) x)
  obtain ⟨hR_ana, Ω_e, r_e, hOΩe, hμ0e, hΩe_c, hre_pos, hre_le_c, hRInv_ana_e, hR_mut_inv⟩ :=
    h4b2b_remainder_mutual_inv hH2 hOΩc hμ0c hrc_pos hPhi1c_ana hPhi1Invc_ana (fun μ hμ => (hPhi1c_0 μ hμ).1)
      hPhi1c_inv hCmat_ana hC_sym_and_R_id
  have hwp_R := h2_weightedPath_param_analytic hH2 hOΩe hre_pos
    (hR_ana.mono fun _ hp => ⟨hΩe_c hp.1, Metric.ball_subset_ball hre_le_c hp.2⟩)
    (fun μ hμ => (hC_sym_and_R_id μ (hΩe_c hμ)).2.1)
  have hwp_RInv := h2_weightedPath_param_analytic hH2 hOΩe hre_pos hRInv_ana_e
    (fun μ hμ => (hC_sym_and_R_id μ (hΩe_c hμ)).2.2)
  let r_wp : ℝ := r_e / 8
  have hrwp_pos : 0 < r_wp := hwp_R.1
  have hrwp_le : r_wp ≤ r_e := by dsimp only [r_wp]; linarith
  let φ_tot : ℂ → E_μ → H2ContactPt → H2ContactPt := fun s μ x =>
    h2WeightedLeading 1 (h4b2bShearMat s (Cmat μ)) (h2WeightedPath (R μ) s x)
  let ψ_tot : ℂ → E_μ → H2ContactPt → H2ContactPt := fun s μ x =>
    h2WeightedPath (RInv μ) s (h2WeightedLeading 1 (h4b2bShearMat (-s) (Cmat μ)) x)
  let c_tot : ℂ → E_μ → H2ContactPt → ℂ := fun s μ x => mu1 μ (h2WeightDil s x)
  have hB74_sub2 : Metric.ball (0 : ℂ) (7 / 4) ⊆ Metric.ball (0 : ℂ) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hφtot_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => φ_tot p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_e ×ˢ Metric.ball (0 : H2ContactPt) r_wp) := fun p hp =>
    h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun z : ℂ × E_μ × H2ContactPt => h4b2bShearMat z.1 (Cmat z.2.1))
      analyticAt_const
      (fun i j => h4b2b_shearMat_ana (fun z : ℂ × E_μ × H2ContactPt => z.1) (fun z : ℂ × E_μ × H2ContactPt => Cmat z.2.1)
        analyticAt_fst
        (fun a b => AnalyticAt.comp (f := fun w : ℂ × E_μ × H2ContactPt => w.2.1) (hCmat_ana a b p.2.1 (hΩe_c hp.2.1)) (h2_ana_snd_fst p)) i j)
      (hwp_R.2.2 p ⟨hB74_sub2 hp.1, hp.2.1, hp.2.2⟩)
  have hSneg_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => h2WeightedLeading 1 (h4b2bShearMat (-p.1) (Cmat p.2.1)) p.2.2)
      (Metric.ball (0 : ℂ) 2 ×ˢ Ω_e ×ˢ Metric.ball (0 : H2ContactPt) r_wp) := fun p hp =>
    h2_weightedLeading_ana_at (lam := fun _ => 1) (L := fun z : ℂ × E_μ × H2ContactPt => h4b2bShearMat (-z.1) (Cmat z.2.1))
      analyticAt_const
      (fun i j => h4b2b_shearMat_ana (fun z : ℂ × E_μ × H2ContactPt => -z.1) (fun z : ℂ × E_μ × H2ContactPt => Cmat z.2.1)
        analyticAt_fst.neg
        (fun a b => AnalyticAt.comp (f := fun w : ℂ × E_μ × H2ContactPt => w.2.1) (hCmat_ana a b p.2.1 (hΩe_c hp.2.1)) (h2_ana_snd_fst p)) i j)
      (h2_ana_snd_snd p)
  obtain ⟨Ω_f, r_f, hOΩf, hμ0f, hΩf_e, hrf_pos, hrf_le_wp, _, hSneg_maps⟩ :=
    h2_tube_shrink Metric.isOpen_ball hOΩe hμ0e (by norm_num : (0 : ℝ) ≤ 7 / 4)
      (fun t ht => by simp only [Metric.mem_closedBall, Metric.mem_ball] at ht ⊢; linarith)
      hrwp_pos hrwp_pos hSneg_ana.continuousOn hSneg_ana.continuousOn
      (fun t _ μ hμ => (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 (-t) (hC_sym_and_R_id μ (hΩe_c hμ)).1)).2.2.2.1)
      (fun t _ μ hμ => (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 (-t) (hC_sym_and_R_id μ (hΩe_c hμ)).1)).2.2.2.1)
  have hΩf_c : Ω_f ⊆ Ω_c := hΩf_e.trans hΩe_c
  have hψtot_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => ψ_tot p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f) := fun p hp =>
    AnalyticAt.comp (f := fun z : ℂ × E_μ × H2ContactPt =>
        (z.1, z.2.1, h2WeightedLeading 1 (h4b2bShearMat (-z.1) (Cmat z.2.1)) z.2.2))
      (hwp_RInv.2.2 _ ⟨hB74_sub2 hp.1, hΩf_e hp.2.1, (hSneg_maps p.1 (Metric.ball_subset_closedBall hp.1) p.2.1 hp.2.1 p.2.2 hp.2.2).1⟩)
      (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod (h2_ana_snd_fst p)
        (hSneg_ana p ⟨hB74_sub2 hp.1, hΩf_e hp.2.1, Metric.ball_subset_ball hrf_le_wp hp.2.2⟩)))
  have hctot_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => c_tot p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f) := fun p hp =>
    AnalyticAt.comp (f := fun z : ℂ × E_μ × H2ContactPt => (z.2.1, h2WeightDil z.1 z.2.2))
      (hmu1_ana _ ⟨hΩf_c hp.2.1, Metric.ball_subset_ball hre_le_c
        (hwp_R.2.1 p ⟨hB74_sub2 hp.1, hΩf_e hp.2.1, Metric.ball_subset_ball hrf_le_wp hp.2.2⟩)⟩)
      (h2_analyticAt_prod (h2_ana_snd_fst p)
        (AnalyticAt.comp (f := fun z : ℂ × E_μ × H2ContactPt => (z.1, z.2.2))
          (h2_weightDil_ana p.1 p.2.2) (h2_analyticAt_prod analyticAt_fst (h2_ana_snd_snd p))))
  have hctot_ne : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
      c_tot t μ x ≠ 0 := fun t ht μ hμ x hx =>
    hmu1_ne μ (hΩf_c hμ) _ (Metric.ball_subset_ball hre_le_c
      (hwp_R.2.1 (t, μ, x) ⟨hB74_sub2 ht, hΩf_e hμ, Metric.ball_subset_ball hrf_le_wp hx⟩))
  have hdil_zero_pt : ∀ s : ℂ, h2WeightDil s 0 = 0 := fun _ =>
    Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hdil1 : ∀ x : H2ContactPt, h2WeightDil 1 x = x := fun _ =>
    Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hφtot_0_x : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, φ_tot t μ 0 = 0 ∧ ψ_tot t μ 0 = 0 := fun t _ μ hμ => by
    have hR0 : h2WeightedPath (R μ) t 0 = 0 := by
      by_cases ht : t = 0
      · simp [h2WeightedPath, ht]
      · simp only [h2WeightedPath, ht, ↓reduceIte, hdil_zero_pt, R, (hC_sym_and_R_id μ (hΩf_c hμ)).2.1.2.1]
    have hRI0 : h2WeightedPath (RInv μ) t 0 = 0 := by
      by_cases ht : t = 0
      · simp [h2WeightedPath, ht]
      · simp only [h2WeightedPath, ht, ↓reduceIte, hdil_zero_pt, RInv, (hC_sym_and_R_id μ (hΩf_c hμ)).2.2.2.1]
    have hSpos0 : h2WeightedLeading 1 (h4b2bShearMat t (Cmat μ)) 0 = 0 :=
      (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 t (hC_sym_and_R_id μ (hΩf_c hμ)).1)).2.2.2.1
    have hSneg0 : h2WeightedLeading 1 (h4b2bShearMat (-t) (Cmat μ)) 0 = 0 :=
      (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 (-t) (hC_sym_and_R_id μ (hΩf_c hμ)).1)).2.2.2.1
    exact ⟨by simp [φ_tot, hR0, hSpos0], by simp [ψ_tot, hSneg0, hRI0]⟩
  have hφtot_at0 : ∀ μ ∈ Ω_f, ∀ x : H2ContactPt, φ_tot 0 μ x = x ∧ ψ_tot 0 μ x = x := fun μ _ x =>
    ⟨by simp [φ_tot, h2WeightedPath, h4b2bShearMat_zero], by simp [ψ_tot, h2WeightedPath, h4b2bShearMat_zero]⟩
  have hφtot_at1 : ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
      φ_tot 1 μ x = Phi1_c μ x ∧ ψ_tot 1 μ x = Phi1Inv_c μ x ∧ c_tot 1 μ x = mu1 μ x := fun μ hμ x _ => by
    have hSp := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 1 (hC_sym_and_R_id μ (hΩf_c hμ)).1)).2.2.2.2.2.2.2
    rw [h4b2bShearMat_inv_eq 1 (Cmat μ), inv_one] at hSp
    refine ⟨?_, ?_, by simp [c_tot, hdil1]⟩
    · simp only [φ_tot, h2WeightedPath, one_ne_zero, ↓reduceIte, inv_one, hdil1, R]; exact (hSp (Phi1_c μ x)).2
    · simp only [ψ_tot, h2WeightedPath, one_ne_zero, ↓reduceIte, inv_one, hdil1, RInv]
      rw [(hSp x).2]
  have hφtot_inv : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
      ψ_tot t μ (φ_tot t μ x) = x ∧ φ_tot t μ (ψ_tot t μ x) = x := fun t ht μ hμ x hx => by
    have hSp := (hH2.2.1 1 _ (h4b2bShearMat_isCSp4 t (hC_sym_and_R_id μ (hΩf_c hμ)).1)).2.2.2.2.2.2.2
    rw [h4b2bShearMat_inv_eq t (Cmat μ), inv_one] at hSp
    have hwp_inv : ∀ y ∈ Metric.ball (0 : H2ContactPt) r_wp,
        h2WeightedPath (RInv μ) t (h2WeightedPath (R μ) t y) = y ∧
        h2WeightedPath (R μ) t (h2WeightedPath (RInv μ) t y) = y := fun y hy => by
      by_cases ht0 : t = 0
      · subst ht0; simp [h2WeightedPath]
      · have hd1 : h2WeightDil t (h2WeightDil t⁻¹ (R μ (h2WeightDil t y))) = R μ (h2WeightDil t y) := by
          refine Prod.ext (by simp [h2WeightDil]; field_simp [ht0])
            (Prod.ext (funext fun _ => by simp [h2WeightDil]; field_simp [ht0])
              (funext fun _ => by simp [h2WeightDil]; field_simp [ht0]))
        have hd2 : h2WeightDil t (h2WeightDil t⁻¹ (RInv μ (h2WeightDil t y))) = RInv μ (h2WeightDil t y) := by
          refine Prod.ext (by simp [h2WeightDil]; field_simp [ht0])
            (Prod.ext (funext fun _ => by simp [h2WeightDil]; field_simp [ht0])
              (funext fun _ => by simp [h2WeightDil]; field_simp [ht0]))
        have hd0 : h2WeightDil t⁻¹ (h2WeightDil t y) = y := by
          refine Prod.ext (by simp [h2WeightDil]; field_simp [ht0])
            (Prod.ext (funext fun _ => by simp [h2WeightDil]; field_simp [ht0])
              (funext fun _ => by simp [h2WeightDil]; field_simp [ht0]))
        have hty : h2WeightDil t y ∈ Metric.ball (0 : H2ContactPt) r_e :=
          hwp_R.2.1 (t, μ, y) ⟨hB74_sub2 ht, hΩf_e hμ, hy⟩
        have hri : RInv μ (R μ (h2WeightDil t y)) = h2WeightDil t y ∧
            R μ (RInv μ (h2WeightDil t y)) = h2WeightDil t y :=
          hR_mut_inv μ (hΩf_e hμ) (h2WeightDil t y) hty
        simp only [h2WeightedPath, ht0, ↓reduceIte, hd1, hd2, hri.1, hri.2, hd0, and_self]
    refine ⟨?_, ?_⟩
    · dsimp only [ψ_tot, φ_tot]; rw [(hSp _).1]
      exact (hwp_inv x (Metric.ball_subset_ball hrf_le_wp hx)).1
    · dsimp only [φ_tot, ψ_tot]
      have hSx := (hSneg_maps t (Metric.ball_subset_closedBall ht) μ hμ x hx).1
      rw [(hwp_inv _ hSx).2]; exact (hSp x).2
  have hφtot_cont : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
      ∀ v : H2ContactPt, h2Alpha (φ_tot t μ x) (fderiv ℂ (φ_tot t μ) x v) = c_tot t μ x * h2Alpha x v :=
    h4b2b_weighted_path_contact_law hH2 hΩf_e hΩf_c hre_le_c hrf_le_wp hPhi1c_ana
      (fun μ hμ => (hPhi1c_0 μ hμ).2.2) hPhi1c_cont (fun μ hμ => (hC_sym_and_R_id μ hμ).1)
      hR_ana hwp_R.2.1 hwp_R.2.2
  have hΩf_1 : Ω_f ⊆ Ω_1 := hΩf_c.trans hΩc_sub
  have hrf_le_c : r_f ≤ r_c := (hrf_le_wp.trans hrwp_le).trans hre_le_c
  have hrf_le_0 : r_f ≤ r0 := hrf_le_c.trans hrc_le
  have hEmbQ_norm : ∀ q : G1Q, ‖((0 : ℂ), q, (0 : G1Q))‖ = ‖q‖ := fun q => by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_left (norm_nonneg q), max_eq_right (norm_nonneg q)]
  have hEmbQ_ball : ∀ {r : ℝ} {q : G1Q}, q ∈ Metric.ball (0 : G1Q) r →
      ((0 : ℂ), q, (0 : G1Q)) ∈ Metric.ball (0 : H2ContactPt) r := fun {r} {q} hq => by
    simpa [Metric.mem_ball, dist_zero_right, hEmbQ_norm] using hq
  have hΦ1_at1_symp : ∀ μ ∈ Ω_f, ∀ q ∈ h2ConicTube 0 r_f,
      f1ContactSymplect (fun y => h2ToP9Pt (φ_tot 1 μ (p9ToH2Pt y)))
        (fun y => c_tot 1 μ (p9ToH2Pt y)) q = Φ1 μ q := fun μ hμ q hq => by
    have hq_c : q ∈ h2ConicTube 0 r_c := ⟨hq.1, hq.2.trans_le hrf_le_c⟩
    rw [hΦ1_eq_symp μ (hΩf_c hμ) q hq_c]
    have hxq : p9ToH2Pt (f1PhaseToContact q) ∈ Metric.ball (0 : H2ContactPt) r_f := by
      simpa [Metric.mem_ball, dist_zero_right] using hq.2
    simp only [f1ContactSymplect, (hφtot_at1 μ hμ _ hxq).1, (hφtot_at1 μ hμ _ hxq).2.2]
  have hL0_props := h4b2b_weighted_path_L0 (Cmat := Cmat) hΩc_sub hΩf_e hΩf_c hrc_le hre_le_c hrf_le_wp
    hχ1_ana (fun μ hμ => (hNorm0 μ hμ).2.2.2) (fun μ hμ q hq => (hBase μ hμ q hq).2.2.1)
    hPhi1c_L0 hwp_R.2.1
  have hL0_at1 : ∀ μ ∈ Ω_f, ∀ q ∈ Metric.ball (0 : G1Q) r_f,
      φ_tot 1 μ (0, q, 0) = (0, χ1 μ q, 0) ∧ ψ_tot 1 μ (0, q, 0) = (0, χ1Inv μ q, 0) := fun μ hμ q hq => by
    have h1 := hφtot_at1 μ hμ (0, q, 0) (hEmbQ_ball hq)
    have h2 := hPhi1c_L0 μ (hΩf_c hμ) q (Metric.ball_subset_ball hrf_le_c hq)
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.2⟩
  exact ⟨Ω_f, r_f, φ_tot, ψ_tot, c_tot, hOΩf, hμ0f, hΩf_1, hrf_pos, hrf_le_0,
    hφtot_ana.mono (fun _ hp => ⟨hp.1, hΩf_e hp.2.1, Metric.ball_subset_ball hrf_le_wp hp.2.2⟩),
    hψtot_ana, hctot_ana, hctot_ne, hφtot_0_x, hφtot_at0, hφtot_inv, hφtot_cont,
    hΦ1_at1_symp, hL0_props, hL0_at1⟩

/-- Definitional bridge `h3Act = g1Act` without triggering `Complex.mulAux` reduction. -/
private lemma h4b2b_h3Act_eq_g1Act (m : ℤ) (P : F1ZSym) (f : G1ModForm) :
    h3Act m P f = g1Act m P f := by
  funext r q t
  unfold h3Act g1Act h3SymTaylorCoeff g1SymTaylorCoeff h3WeylZ g1WeylZ
    h3ModDt g1ModDt h3ModIterQ g1ModIterQ h3ModDq g1ModDq h3ModPiece g1ModPiece
  rfl

/-- Step 8a of `h4b2b_normalized_generator`: forward annihilation `g1Act 1 (φ_tot_op μ P) (u_R μ) = 0`. -/
private lemma h4b2b_normgen_ann_fwd
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF6 : T_f_6_tube_transport_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω' : Set E_μ} {D_t : Set ℂ} {r_src r_tgt r_f r_v2 r_v3 : ℝ}
    {H_tot : ℂ → E_μ → F1PhasePt → ℂ} {Φ_tot Ψ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt}
    {B_tot : E_μ → ℂ → F1ZSym}
    {χR χRInv : E_μ → ℂ → G1Q → G1Q} {lamR JR : E_μ → ℂ → G1Q → ℂ}
    {φ_tot_op : E_μ → F1ZSym → F1ZSym}
    (hO' : IsOpen Ω') (h1Dt : (1 : ℂ) ∈ D_t)
    (hrv3_p : 0 < r_v3) (hrv2_v3 : r_v2 ≤ r_v3) (hrv3_tgt : r_v3 ≤ r_tgt)
    (hrtgt_src : r_tgt ≤ r_src) (hrv3_f : r_v3 ≤ r_f)
    (hFlow_empty : ∀ μ ∈ Ω', f4IsClassicalTubeFlow D_t (Set.univ : Set ℂ) (h2ConicTube 0 r_src) ∅ (h2ConicTube 0 r_f)
      (fun t _ => H_tot t μ) (fun t _ => Φ_tot t μ) (fun t _ => Ψ_tot t μ))
    (hFlow_all_empty : f4IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r_src) ∅ (h2ConicTube 0 r_f) H_tot Φ_tot Ψ_tot)
    (hB_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') (h2ConicTube 0 r_f) (fun x : ℂ × E_μ => B_tot x.2 x.1))
    (hMaps_tgt : ∀ a ∈ D_t, ∀ μ ∈ Ω', Set.MapsTo (Φ_tot a μ) (h2ConicTube 0 r_tgt) (h2ConicTube 0 r_src))
    (hT6_fwd_2 : ∀ (m : ℤ) (t0 : ℂ) (μ0 : E_μ) (W_tgt : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ0 ∈ Ω' → IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ h2ConicTube 0 r_f →
      (∀ q ∈ W_tgt, Φ_tot t0 μ0 q ∈ h2ConicTube 0 r_src) → f1ZIsAnalytic m (h2ConicTube 0 r_src) P →
      f1ZIsAnalytic m W_tgt (f4NormalTransportZ (fun τ => B_tot μ0 τ) (fun τ => Φ_tot τ μ0) (fun τ => Ψ_tot τ μ0) m P t0))
    (hT6_fwd_deriv : ∀ (t0 : ℂ) (μ0 : E_μ) (q0 : F1PhasePt),
      t0 ∈ D_t → μ0 ∈ Ω' → q0 ∈ h2ConicTube 0 r_f → Φ_tot t0 μ0 q0 ∈ h2ConicTube 0 r_src →
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (h2ConicTube 0 r_src) P → ∀ d ≤ m,
      HasDerivAt (fun τ => f4NormalTransportZ (fun τ => B_tot μ0 τ) (fun τ => Φ_tot τ μ0) (fun τ => Ψ_tot τ μ0) m P τ d q0.1 q0.2)
        (f1ZComm 1 m (B_tot μ0 t0) (f4NormalTransportZ (fun τ => B_tot μ0 τ) (fun τ => Φ_tot τ μ0) (fun τ => Ψ_tot τ μ0) m P t0) d q0.1 q0.2) t0)
    (hφ_tot_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (φ_tot_op μ) (Φ_tot 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ h2ConicTube 0 r_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h2ConicTube 0 r_tgt →
        Set.MapsTo (Φ_tot 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_op μ P) (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m P 1))
    (hχR_v2_v3 : ∀ μ ∈ Ω', ∀ qt ∈ g1ConeDom (Metric.ball (0 : G1Q) r_v2), χR μ 1 qt.1 ∈ Metric.ball (0 : G1Q) r_v3)
    (hGen_ana3 : g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) g1ModGen)
    (huR_ana2 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
      (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) g1ModGen 1))
    (hG2_1_lin : ∀ μ ∈ Ω', ∀ a ∈ D_t, ∀ (d : ℤ) (c : ℂ) (m₁ m₂ : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) m₁ →
      g1ModIsAnalytic d (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) m₂ →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
        (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) (g1ModSmul c m₁) a)
        (g1ModSmul c (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) m₁ a)))
    (hG2_1_semi : ∀ μ ∈ Ω', ∀ (mOp d : ℤ) (P : F1ZSym) (φ : ℂ → F1ZSym → F1ZSym) (m : G1ModForm),
      f1ZIsAnalytic mOp (g1Tube (Metric.ball (0 : G1Q) r_v3) r_v3 r_v3) P →
      g1ModIsAnalytic d (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) m →
      (∀ a ∈ D_t, f1ZIsAnalytic mOp (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) (φ a P)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => φ p.1 P (mOp - ↑l) p.2.1 p.2.2)
        (D_t ×ˢ g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3)) →
      f1ZEqOn (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) (φ 0 P) P →
      (∀ a ∈ D_t, ∀ l : ℕ, ∀ pt ∈ g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3,
        deriv (fun u => φ u P (mOp - ↑l) pt.1 pt.2) a =
          f1ZComm 1 mOp (B_tot μ a) (φ a P) (mOp - ↑l) pt.1 pt.2) →
      ∀ a ∈ D_t, g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
        (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) (g1Act mOp P m) a)
        (g1Act mOp (φ a P) (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) m a)))
    (hG2_1_loc : ∀ μ ∈ Ω', ∀ a ∈ D_t, ∀ (V_loc : Set G1Q) (m₁ m₂ : G1ModForm),
      IsOpen V_loc → V_loc ⊆ Metric.ball (0 : G1Q) r_v3 → g1ModEqOn (g1ConeDom V_loc) m₁ m₂ →
      ∀ qt ∈ g1ConeDom (Metric.ball (0 : G1Q) r_v2), χR μ a qt.1 ∈ V_loc →
      ∀ r : ℕ, g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) m₁ a r qt.1 qt.2 =
        g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) m₂ a r qt.1 qt.2)
    {μ : E_μ} (hμ : μ ∈ Ω') {P : F1ZSym}
    (hP_all : f1ZIsAnalytic 1 f1ConicSector P)
    (hP_ann : g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) (g1Act 1 P g1ModGen) g1ModZero) :
    g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
      (g1Act 1 (φ_tot_op μ P) (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) g1ModGen 1)) g1ModZero := by
  let U_src := h2ConicTube 0 r_src
  let U_big := h2ConicTube 0 r_f
  let U_v3 := h2ConicTube 0 r_v3
  let u_R : G1ModForm := g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) g1ModGen 1
  have hP_src : f1ZIsAnalytic 1 U_src P :=
    h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_src).1 (h2_conicTube_basics 0 r_src).2.1 (fun _ h => h.1) hP_all
  have hSub_V2v3 : g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3 ⊆ U_v3 := fun pt hpt => by
    rw [show U_v3 = g1Tube (Metric.ball (0 : G1Q) r_v3) r_v3 r_v3 from h4b2b_h2ConicTube_eq_g1Tube hrv3_p]
    exact ⟨hpt.1, Metric.ball_subset_ball hrv2_v3 hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩
  have hP_v3 : f1ZIsAnalytic 1 (g1Tube (Metric.ball (0 : G1Q) r_v3) r_v3 r_v3) P :=
    h4b2c_f1ZIsAnalytic_mono_set hA (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _) (fun _ h => h.1) hP_all
  let φ_fam : ℂ → F1ZSym → F1ZSym := fun a Q =>
    f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) 1 Q a
  have hT7 := hF6.2.2.2.2.2.2 E_μ D_t Ω' U_src U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t) 1 (fun _ => P)
    hFlow_all_empty hB_fam.1
    ⟨hO', (h2_conicTube_basics 0 r_src).1, (h2_conicTube_basics 0 r_src).2.1, fun _ _ => hP_src.1,
      fun r => ⟨fun x hx => (hP_src.2.2.2.1 r).1 x.2 hx.2 |>.comp analyticAt_snd, fun _ _ => (hP_src.2.2.2.1 r).2⟩⟩
  have hMaps_v2 : ∀ a ∈ D_t, ∀ q ∈ g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3, Φ_tot a μ q ∈ U_src := fun a ha q hq =>
    hMaps_tgt a ha μ hμ ⟨(hSub_V2v3 hq).1, (hSub_V2v3 hq).2.trans_le hrv3_tgt⟩
  have hSemi := hG2_1_semi μ hμ 1 0 P φ_fam g1ModGen hP_v3 hGen_ana3
    (fun a ha => hT6_fwd_2 1 a μ (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) P ha hμ
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
      (hSub_V2v3.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_f⟩) (hMaps_v2 a ha) hP_src)
    (fun l p hp => AnalyticAt.comp (f := fun z : ℂ × F1PhasePt => (z.1, μ, z.2))
      (hT7.2 (1 - (l : ℤ)) (p.1, μ, p.2) ⟨hp.1, hμ, ⟨(hSub_V2v3 hp.2).1, (hSub_V2v3 hp.2).2.trans_le hrv3_f⟩, hMaps_v2 p.1 hp.1 p.2 hp.2⟩)
      (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const analyticAt_snd)))
    (fun d q hq => h4b2b_f4NormalTransportZ_at_zero hF1 (hFlow_empty μ hμ) hP_src d q
      ⟨⟨(hSub_V2v3 hq).1, (hSub_V2v3 hq).2.trans_le hrv3_f⟩, ⟨(hSub_V2v3 hq).1, (hSub_V2v3 hq).2.trans_le (hrv3_tgt.trans hrtgt_src)⟩⟩)
    (fun a ha l pt hpt => (hT6_fwd_deriv a μ pt ha hμ ⟨(hSub_V2v3 hpt).1, (hSub_V2v3 hpt).2.trans_le hrv3_f⟩
      (hMaps_v2 a ha pt hpt) 1 P hP_src (1 - (l : ℤ)) (by omega)).deriv)
    1 h1Dt
  have hS0 : g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
      (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) (g1Act 1 P g1ModGen) 1) g1ModZero := by
    have hLoc := hG2_1_loc μ hμ 1 h1Dt (Metric.ball 0 r_v3) (g1Act 1 P g1ModGen) g1ModZero
      Metric.isOpen_ball Set.Subset.rfl hP_ann
    have hZero_ana : g1ModIsAnalytic 1 (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) g1ModZero :=
      ⟨(Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
       fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ hqt => hqt.2,
       fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [g1ModPiece, g1ModZero]⟩,
       fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [g1ModZero]⟩⟩
    have hLin := hG2_1_lin μ hμ 1 h1Dt 1 0 g1ModZero g1ModZero hZero_ana hZero_ana
    intro r qt hqt
    have h1 := hLoc qt hqt (hχR_v2_v3 μ hμ qt hqt) r
    have h2 := hLin r qt hqt
    have hzsm : g1ModSmul (0 : ℂ) g1ModZero = g1ModZero := by funext _ _ _; simp [g1ModSmul, g1ModZero]
    rw [hzsm] at h2
    exact h1.trans (h2.trans (by simp [g1ModSmul, g1ModZero]))
  have hEq_op : f1ZEqOn (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) (φ_tot_op μ P) (φ_fam 1 P) :=
    (hφ_tot_spec μ hμ).2 U_src (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) 1 P
      (h2_conicTube_basics 0 r_src).1 (h2_conicTube_basics 0 r_src).2.1 Set.Subset.rfl
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
      (hSub_V2v3.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_tgt⟩) (hMaps_v2 1 h1Dt) hP_src
  have hAct_congr : g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
      (g1Act 1 (φ_tot_op μ P) u_R) (g1Act 1 (φ_fam 1 P) u_R) := by
    have hP1 := ((hφ_tot_spec μ hμ).1 U_src (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3)
      (h2_conicTube_basics 0 r_src).1 (h2_conicTube_basics 0 r_src).2.1 Set.Subset.rfl
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
      (hSub_V2v3.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_tgt⟩) (hMaps_v2 1 h1Dt)).2.2.2.2.1 1 P hP_src |>.1
    have hP2 := h4b2c_f1ZIsAnalytic_congr hA hP1 hEq_op
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball 0 r_v2 ∧ pt.2 ≠ 0}
    have hW_o : IsOpen W2 := by
      change IsOpen ((fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) ⁻¹' Metric.ball 0 r_v2 ∩
        Prod.snd ⁻¹' {t : ℂ | t ≠ 0})
      exact (Metric.isOpen_ball.preimage (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
    have hW_c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2 :=
      fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
    have hLaws := hA.2.2.1 (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) W2
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _) hW_o hW_c
      (fun pt hpt => ⟨hpt.2, by simpa [g1BaseQ] using hpt.1, by simp [hrv3_p], by simp [hrv3_p], by simp [hrv3_p]⟩)
    have huR_op : opModIsAnalytic 0 W2 (opModOfH3Form 0 u_R) := by
      refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ 0 by omega], ?_⟩
      have hSet : opModToH3Set W2 = g1ConeDom (Metric.ball 0 r_v2) := by
        ext ⟨q, t⟩; simp [opModToH3Set, W2, g1ConeDom, show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
      have hForm : opModToH3Form 0 (opModOfH3Form 0 u_R) = u_R := by
        funext r q t; simp [opModToH3Form, opModOfH3Form,
          show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
      rw [hSet, hForm]; exact huR_ana2 μ hμ
    have hCong := hLaws.1 1 0 (φ_tot_op μ P) (φ_fam 1 P) (opModOfH3Form 0 u_R) (opModOfH3Form 0 u_R)
      hP1 hP2 huR_op huR_op hEq_op (fun _ _ _ => rfl)
    have hStd1 := hA.1.2.2 (Metric.ball 0 r_v2) r_v3 r_v3 W2 1 0 (φ_tot_op μ P) (opModOfH3Form 0 u_R)
      Metric.isOpen_ball hrv3_p hrv3_p hW_o (fun _ h => ⟨h.2, h.1⟩) hP1 huR_op
    have hStd2 := hA.1.2.2 (Metric.ball 0 r_v2) r_v3 r_v3 W2 1 0 (φ_fam 1 P) (opModOfH3Form 0 u_R)
      Metric.isOpen_ball hrv3_p hrv3_p hW_o (fun _ h => ⟨h.2, h.1⟩) hP2 huR_op
    intro r qt hqt
    have hpt_mem : ((qt.1 0, qt.1 1), qt.2) ∈ W2 :=
      ⟨by simpa [show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] using hqt.1, hqt.2⟩
    have hEq := (hStd1 (1 - r) _ hpt_mem).symm.trans ((hCong (1 - r) _ hpt_mem).trans (hStd2 (1 - r) _ hpt_mem))
    have hForm : opModToH3Form 0 (opModOfH3Form 0 u_R) = u_R := by
      funext k q t; simp [opModToH3Form, opModOfH3Form,
        show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
    simp only [opStdModAct, opModOfH3Form, add_zero, hForm, h4b2b_h3Act_eq_g1Act,
      show (1 : ℤ) - r ≤ 1 by omega, ↓reduceIte, sub_sub_cancel, Int.toNat_natCast,
      show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] at hEq
    exact hEq
  intro r qt hqt
  exact (hAct_congr r qt hqt).trans ((hSemi r qt hqt).symm.trans (hS0 r qt hqt))

/-- Step 8b of `h4b2b_normalized_generator`: backward annihilation `g1Act 1 (φ_tot_opInv μ P) (u_RInv μ) = 0`. -/
private lemma h4b2b_normgen_ann_inv
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hG1 : T_g_1_local_model_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω' : Set E_μ} {r_src r_tgt r_inv r_w3 r_w2 r_v3 r_v2 r_v1 r_v0 r_f : ℝ}
    {H_tot : ℂ → E_μ → F1PhasePt → ℂ} {Φ_tot Ψ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt}
    {B_tot : E_μ → ℂ → F1ZSym}
    {χR χRInv : E_μ → ℂ → G1Q → G1Q} {lamR JR : E_μ → ℂ → G1Q → ℂ}
    {φ_tot_op φ_tot_opInv : E_μ → F1ZSym → F1ZSym} {Φ_rev : ℂ → ℂ × E_μ → F1PhasePt → F1PhasePt}
    (hO' : IsOpen Ω')
    (hrv3_p : 0 < r_v3) (hrv1_v3 : r_v1 ≤ r_v3) (hrv2_v3 : r_v2 ≤ r_v3) (hrv3_w2 : r_v3 ≤ r_w2)
    (hrv3_w3 : r_v3 ≤ r_w3) (hrw3_tgt : r_w3 ≤ r_tgt) (hrtgt_src : r_tgt ≤ r_src)
    (hrv3_tgt : r_v3 ≤ r_tgt) (hrv3_f : r_v3 ≤ r_f)
    (hrv1_f : r_v1 ≤ r_f) (hrv2_f : r_v2 ≤ r_f) (hrv0_f : r_v0 ≤ r_f)
    (hFlow_all : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) (3 / 2)) Ω' (h2ConicTube 0 r_src) ∅ (h2ConicTube 0 r_f) H_tot Φ_tot Ψ_tot)
    (hLeftInv_tot : ∀ μ ∈ Ω', ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ q ∈ h2ConicTube 0 r_f,
      Φ_tot t μ q ∈ h2ConicTube 0 r_src → Ψ_tot t μ (Φ_tot t μ q) = q)
    (hB_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) (3 / 2) ×ˢ Ω') (h2ConicTube 0 r_f) (fun x : ℂ × E_μ => B_tot x.2 x.1))
    (hB_prin : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_f, f1Principal 1 (B_tot μ t) q = H_tot t μ q)
    (hMaps_w2_w3 : ∀ a ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', Set.MapsTo (Φ_tot a μ) (h2ConicTube 0 r_w2) (h2ConicTube 0 r_w3))
    (hφ_tot_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (φ_tot_op μ) (Φ_tot 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ h2ConicTube 0 r_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h2ConicTube 0 r_tgt →
        Set.MapsTo (Φ_tot 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_op μ P) (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m P 1))
    (hφ_tot_opInv_sh : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_inv) (h2ConicTube 0 r_w3) (φ_tot_opInv μ) (Φ_rev 1 (1, μ)))
    (hΦrev_maps_w3_inv : ∀ μ ∈ Ω', Set.MapsTo (Φ_rev 1 (1, μ)) (h2ConicTube 0 r_w3) (h2ConicTube 0 r_inv))
    (hφ_right_inv : ∀ μ ∈ Ω', ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (h2ConicTube 0 r_inv) Q →
      f1ZEqOn (h2ConicTube 0 r_w2) (φ_tot_op μ (φ_tot_opInv μ Q)) Q)
    (huRInv_ana2 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v2))
      (g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1 g1ModGen))
    (huRInv_right1 : ∀ μ ∈ Ω', g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1))
      (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ)
        (g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1 g1ModGen) 1) g1ModGen)
    (hG2_0_evol_ana : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v1))
      (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ)
        (g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1 g1ModGen) 1))
    (hG2_0_leftinv : ∀ μ ∈ Ω', ∀ m : G1ModForm, g1ModIsAnalytic 1 (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) m →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v0))
        (g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1
          (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) m 1)) m)
    (hG2_0_semi : ∀ μ ∈ Ω', ∀ (mOp d : ℤ) (P : F1ZSym) (φ : ℂ → F1ZSym → F1ZSym) (m : G1ModForm),
      f1ZIsAnalytic mOp (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) P →
      g1ModIsAnalytic d (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) m →
      (∀ a ∈ Metric.ball (0 : ℂ) (3 / 2), f1ZIsAnalytic mOp (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) (φ a P)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => φ p.1 P (mOp - ↑l) p.2.1 p.2.2)
        (Metric.ball (0 : ℂ) (3 / 2) ×ˢ g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3)) →
      f1ZEqOn (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) (φ 0 P) P →
      (∀ a ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ l : ℕ, ∀ pt ∈ g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3,
        deriv (fun u => φ u P (mOp - ↑l) pt.1 pt.2) a =
          f1ZComm 1 mOp (B_tot μ a) (φ a P) (mOp - ↑l) pt.1 pt.2) →
      ∀ a ∈ Metric.ball (0 : ℂ) (3 / 2), g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1))
        (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) (g1Act mOp P m) a)
        (g1Act mOp (φ a P) (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) m a)))
    (hχR_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χR p.1.1 p.1.2 p.2 i)
      ((Ω' ×ˢ Metric.ball (0 : ℂ) (3 / 2)) ×ˢ Metric.ball (0 : G1Q) r_f))
    (hχRInv_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χRInv p.1.1 p.1.2 p.2 i)
      ((Ω' ×ˢ Metric.ball (0 : ℂ) (3 / 2)) ×ˢ Metric.ball (0 : G1Q) r_f))
    (hlamR_ana : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lamR p.1.1 p.1.2 p.2)
      ((Ω' ×ˢ Metric.ball (0 : ℂ) (3 / 2)) ×ˢ Metric.ball (0 : G1Q) r_f))
    (hχR_at0 : ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_v0, χR μ 0 q = q)
    (hχRInv_01 : ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_v0, χRInv μ 1 q ∈ Metric.ball (0 : G1Q) r_v1)
    (hχR_12 : ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_v1, χR μ 1 q ∈ Metric.ball (0 : G1Q) r_v2)
    (hχRInv_23 : ∀ μ ∈ Ω', ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ q ∈ Metric.ball (0 : G1Q) r_v2, χRInv μ t q ∈ Metric.ball (0 : G1Q) r_v3)
    (hχR_rightinv : ∀ μ ∈ Ω', ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ q ∈ Metric.ball (0 : G1Q) r_v2, χR μ t (χRInv μ t q) = q)
    (hχR_leftinv : ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_v1, χRInv μ 1 (χR μ 1 q) = q)
    (hlamR_ne : ∀ μ ∈ Ω', ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ q ∈ Metric.ball (0 : G1Q) r_f, lamR μ t q ≠ 0)
    {μ : E_μ} (hμ : μ ∈ Ω') {P : F1ZSym}
    (hP_all : f1ZIsAnalytic 1 f1ConicSector P)
    (hP_ann : g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1)) (g1Act 1 P g1ModGen) g1ModZero) :
    g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v0))
      (g1Act 1 (φ_tot_opInv μ P) (g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1 g1ModGen)) g1ModZero := by
  let D_t : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  have h0Dt : (0 : ℂ) ∈ D_t := Metric.mem_ball_self (by norm_num)
  have h1Dt : (1 : ℂ) ∈ D_t := by simp only [D_t, Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  let U_big := h2ConicTube 0 r_f
  let U_inv := h2ConicTube 0 r_inv
  let U_w3 := h2ConicTube 0 r_w3
  let U_v3 := h2ConicTube 0 r_v3
  let u_RInv : G1ModForm := g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1 g1ModGen
  have hP_inv : f1ZIsAnalytic 1 U_inv P :=
    h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 (fun _ h => h.1) hP_all
  have hQ_w3 : f1ZIsAnalytic 1 U_w3 (φ_tot_opInv μ P) :=
    ((hφ_tot_opInv_sh μ hμ U_inv U_w3
      (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 Set.Subset.rfl
      (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 Set.Subset.rfl
      (hΦrev_maps_w3_inv μ hμ)).2.2.2.2.1 1 P hP_inv).1
  have hSub_V2v3 : g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3 ⊆ U_v3 := fun pt hpt => by
    rw [show U_v3 = g1Tube (Metric.ball (0 : G1Q) r_v3) r_v3 r_v3 from h4b2b_h2ConicTube_eq_g1Tube hrv3_p]
    exact ⟨hpt.1, Metric.ball_subset_ball hrv2_v3 hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩
  have hSub_V1v3 : g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3 ⊆ U_v3 := fun pt hpt => by
    rw [show U_v3 = g1Tube (Metric.ball (0 : G1Q) r_v3) r_v3 r_v3 from h4b2b_h2ConicTube_eq_g1Tube hrv3_p]
    exact ⟨hpt.1, Metric.ball_subset_ball hrv1_v3 hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩
  have hQ_v2 : f1ZIsAnalytic 1 (g1Tube (Metric.ball (0 : G1Q) r_v2) r_v3 r_v3) (φ_tot_opInv μ P) :=
    h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
      (fun pt hpt => ⟨(hSub_V2v3 hpt).1, (hSub_V2v3 hpt).2.trans_le hrv3_w3⟩) hQ_w3
  have hQ_src_flow : f4IsClassicalTubeFlow D_t Ω' U_w3 ∅ U_big H_tot Φ_tot Ψ_tot := by
    rcases hFlow_all with ⟨h1, h2, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, (h2_conicTube_basics 0 r_w3).1, (h2_conicTube_basics 0 r_w3).2.1, isOpen_empty, fun _ h => h.elim,
      h7, h8, Set.empty_subset _, h10, h11, h12,
      h13.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩,
      fun _ _ _ _ _ h => h.elim,
      fun t ht ν hν z hz => h15 t ht ν hν z ⟨hz.1, hz.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩, h16,
      fun ν hν z hz => h17 ν hν z ⟨hz.1, hz.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩, h18,
      fun t ht ν hν z hz => h19 t ht ν hν z ⟨hz.1, hz.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩, h20⟩
  have hFlow_w3_empty : f4IsClassicalTubeFlow D_t (Set.univ : Set ℂ) U_w3 ∅ U_big
      (fun t _ => H_tot t μ) (fun t _ => Φ_tot t μ) (fun t _ => Ψ_tot t μ) := by
    rcases hQ_src_flow with ⟨h1, _, h3, h4, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    refine ⟨h1, isOpen_univ, h3, h4, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, μ, z.2.2))
        (h10 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
      fun t ht _ _ => h11 t ht μ hμ,
      fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, μ, z.2.2))
        (h12 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
      fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, μ, z.2.2))
        (h13 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
      fun _ _ _ _ _ h => h.elim,
      fun t ht _ _ z hz => h15 t ht μ hμ z hz, fun _ _ q hq => h16 μ hμ q hq,
      fun _ _ z hz => h17 μ hμ z hz, fun t ht _ _ q hq => h18 t ht μ hμ q hq,
      fun t ht _ _ z hz => h19 t ht μ hμ z hz, fun t ht _ _ q hq => h20 t ht μ hμ q hq⟩
  have hT6_w3 := hF6.2.2.2.1 E_μ D_t Ω' U_w3 U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t)
    hQ_src_flow (fun t ht ν hν q hq hΦ => hLeftInv_tot ν hν t ht q hq ⟨hΦ.1, hΦ.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
    hB_fam hB_prin
  have hT7_w3 := hF6.2.2.2.2.2.2 E_μ D_t Ω' U_w3 U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t) 1 (fun _ => φ_tot_opInv μ P)
    hQ_src_flow hB_fam.1
    ⟨hO', (h2_conicTube_basics 0 r_w3).1, (h2_conicTube_basics 0 r_w3).2.1, fun _ _ => hQ_w3.1,
      fun r => ⟨fun x hx => (hQ_w3.2.2.2.1 r).1 x.2 hx.2 |>.comp analyticAt_snd, fun _ _ => (hQ_w3.2.2.2.1 r).2⟩⟩
  let φ_fam : ℂ → F1ZSym → F1ZSym := fun a Q =>
    f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) 1 Q a
  have hMaps_v1 : ∀ a ∈ D_t, ∀ q ∈ g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3, Φ_tot a μ q ∈ U_w3 := fun a ha q hq =>
    hMaps_w2_w3 a ha μ hμ ⟨(hSub_V1v3 hq).1, (hSub_V1v3 hq).2.trans_le hrv3_w2⟩
  have hSemi := hG2_0_semi μ hμ 1 0 (φ_tot_opInv μ P) φ_fam u_RInv hQ_v2 (huRInv_ana2 μ hμ)
    (fun a ha => hT6_w3.2.1 1 a μ (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) (φ_tot_opInv μ P) ha hμ
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
      (hSub_V1v3.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_f⟩) (hMaps_v1 a ha) hQ_w3)
    (fun l p hp => AnalyticAt.comp (f := fun z : ℂ × F1PhasePt => (z.1, μ, z.2))
      (hT7_w3.2 (1 - (l : ℤ)) (p.1, μ, p.2) ⟨hp.1, hμ, ⟨(hSub_V1v3 hp.2).1, (hSub_V1v3 hp.2).2.trans_le hrv3_f⟩, hMaps_v1 p.1 hp.1 p.2 hp.2⟩)
      (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const analyticAt_snd)))
    (fun d q hq => h4b2b_f4NormalTransportZ_at_zero hF1 hFlow_w3_empty hQ_w3 d q
      ⟨⟨(hSub_V1v3 hq).1, (hSub_V1v3 hq).2.trans_le hrv3_f⟩, ⟨(hSub_V1v3 hq).1, (hSub_V1v3 hq).2.trans_le hrv3_w3⟩⟩)
    (fun a ha l pt hpt => ((hT6_w3.2.2 a μ pt ha hμ ⟨(hSub_V1v3 hpt).1, (hSub_V1v3 hpt).2.trans_le hrv3_f⟩
      (hMaps_v1 a ha pt hpt)).2.2.2.2.2.2 1 (φ_tot_opInv μ P) hQ_w3 (1 - (l : ℤ)) (by omega)).deriv)
    1 h1Dt
  have hEq_P : f1ZEqOn (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) (φ_fam 1 (φ_tot_opInv μ P)) P := fun d q hq => by
    have h1 := ((hφ_tot_spec μ hμ).2 U_w3 (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) 1 (φ_tot_opInv μ P)
      (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
      (hSub_V1v3.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_tgt⟩) (hMaps_v1 1 h1Dt) hQ_w3 d q hq).symm
    exact h1.trans (hφ_right_inv μ hμ 1 P hP_inv d q ⟨(hSub_V1v3 hq).1, (hSub_V1v3 hq).2.trans_le hrv3_w2⟩)
  have hS_zero1 : g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1))
      (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) (g1Act 1 (φ_tot_opInv μ P) u_RInv) 1) g1ModZero := by
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball 0 r_v1 ∧ pt.2 ≠ 0}
    have hW_o : IsOpen W1 := by
      change IsOpen ((fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) ⁻¹' Metric.ball 0 r_v1 ∩
        Prod.snd ⁻¹' {t : ℂ | t ≠ 0})
      exact (Metric.isOpen_ball.preimage (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
    have hW_c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1 :=
      fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
    have hLaws := hA.2.2.1 (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) W1
      (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _) hW_o hW_c
      (fun pt hpt => ⟨hpt.2, by simpa [g1BaseQ] using hpt.1, by simp [hrv3_p], by simp [hrv3_p], by simp [hrv3_p]⟩)
    have hP1 : f1ZIsAnalytic 1 (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) P :=
      h4b2c_f1ZIsAnalytic_mono_set hA (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _) (fun _ h => h.1) hP_all
    have hP2 : f1ZIsAnalytic 1 (g1Tube (Metric.ball (0 : G1Q) r_v1) r_v3 r_v3) (φ_fam 1 (φ_tot_opInv μ P)) :=
      h4b2c_f1ZIsAnalytic_congr hA hP1 (fun d q hq => (hEq_P d q hq).symm)
    have hSet : opModToH3Set W1 = g1ConeDom (Metric.ball 0 r_v1) := by
      ext ⟨q, t⟩; simp [opModToH3Set, W1, g1ConeDom, show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
    have hFormOf : ∀ f : G1ModForm, opModToH3Form 0 (opModOfH3Form 0 f) = f := fun f => by
      funext r q t; simp [opModToH3Form, opModOfH3Form,
        show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
    have hSu_op : opModIsAnalytic 0 W1 (opModOfH3Form 0 (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) u_RInv 1)) := by
      refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ 0 by omega], ?_⟩
      rw [hSet, hFormOf]; exact hG2_0_evol_ana μ hμ
    have hGen_op : opModIsAnalytic 0 W1 (opModOfH3Form 0 g1ModGen) := by
      refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ 0 by omega], ?_⟩
      rw [hSet, hFormOf]; exact (hG1.1.2.1 _ Metric.isOpen_ball).1
    have hEq_opm : opModEqOn W1 (opModOfH3Form 0 (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) u_RInv 1))
        (opModOfH3Form 0 g1ModGen) := fun d pt hpt => by
      simp only [opModOfH3Form]; split_ifs with hle
      · exact huRInv_right1 μ hμ (0 - d).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
      · rfl
    have hCong := hLaws.1 1 0 (φ_fam 1 (φ_tot_opInv μ P)) P _ _ hP2 hP1 hSu_op hGen_op hEq_P hEq_opm
    have hStd1 := hA.1.2.2 (Metric.ball 0 r_v1) r_v3 r_v3 W1 1 0 (φ_fam 1 (φ_tot_opInv μ P)) _
      Metric.isOpen_ball hrv3_p hrv3_p hW_o (fun _ h => ⟨h.2, h.1⟩) hP2 hSu_op
    have hStd2 := hA.1.2.2 (Metric.ball 0 r_v1) r_v3 r_v3 W1 1 0 P _
      Metric.isOpen_ball hrv3_p hrv3_p hW_o (fun _ h => ⟨h.2, h.1⟩) hP1 hGen_op
    intro r qt hqt
    have hpt_mem : ((qt.1 0, qt.1 1), qt.2) ∈ W1 :=
      ⟨by simpa [show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] using hqt.1, hqt.2⟩
    have hEq := (hStd1 (1 - r) _ hpt_mem).symm.trans ((hCong (1 - r) _ hpt_mem).trans (hStd2 (1 - r) _ hpt_mem))
    have hAct_eq : g1Act 1 (φ_fam 1 (φ_tot_opInv μ P)) (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) u_RInv 1) r qt.1 qt.2 =
        g1Act 1 P g1ModGen r qt.1 qt.2 := by
      simp only [opStdModAct, opModOfH3Form, add_zero, hFormOf, h4b2b_h3Act_eq_g1Act,
        show (1 : ℤ) - r ≤ 1 by omega, ↓reduceIte, sub_sub_cancel, Int.toNat_natCast,
        show (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 from funext fun i => by fin_cases i <;> rfl] at hEq
      exact hEq
    exact (hSemi r qt hqt).trans (hAct_eq.trans (hP_ann r qt hqt))
  have hm_ana2 : g1ModIsAnalytic 1 (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (g1Act 1 (φ_tot_opInv μ P) u_RInv) :=
    (hG1.2.2.2.1 (Metric.ball 0 r_v2) r_v3 r_v3 Metric.isOpen_ball hrv3_p hrv3_p).1 1 0
      (φ_tot_opInv μ P) u_RInv hQ_v2 (huRInv_ana2 μ hμ)
  have hLeftInv0 := hG2_0_leftinv μ hμ (g1Act 1 (φ_tot_opInv μ P) u_RInv) hm_ana2
  have h1ms_Dt : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - (s : ℂ)) ∈ D_t := fun s hs => by
    simp only [D_t, Metric.mem_ball, dist_zero_right]
    have h : ‖(1 : ℂ) - (s : ℂ)‖ = 1 - s := by
      rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith [hs.1]
  have hInv0_zero := h4b2b_g2TangentEvolInv_zero_of_eq_zero (V0 := Metric.ball 0 r_v0) (V1 := Metric.ball 0 r_v1)
    (V2 := Metric.ball 0 r_v2) (V3 := Metric.ball 0 r_v3)
    (B := B_tot μ) (χ := χR μ) (χInv := χRInv μ) (lam := lamR μ) (J := JR μ)
    Metric.isOpen_ball Metric.isOpen_ball Metric.isOpen_ball
    (fun s hs => continuousOn_pi.mpr fun i => (hχR_ana i).continuousOn.comp
      ((continuousOn_const (c := (μ, 1 - (s : ℂ)))).prodMk continuousOn_id)
      (fun q hq => ⟨⟨hμ, h1ms_Dt s hs⟩, Metric.ball_subset_ball hrv3_f hq⟩))
    (continuousOn_pi.mpr fun i => (hχRInv_ana i).continuousOn.comp
      ((continuousOn_const (c := (μ, (1 : ℂ)))).prodMk continuousOn_id)
      (fun q hq => ⟨⟨hμ, h1Dt⟩, Metric.ball_subset_ball hrv2_f hq⟩))
    (fun s hs => hlamR_ana.continuousOn.comp
      ((continuousOn_const (c := (μ, 1 - (s : ℂ)))).prodMk continuousOn_id)
      (fun q hq => ⟨⟨hμ, h1ms_Dt s hs⟩, Metric.ball_subset_ball hrv3_f hq⟩))
    (hlamR_ana.continuousOn.comp
      ((continuousOn_const (c := (μ, (1 : ℂ)))).prodMk continuousOn_id)
      (fun q hq => ⟨⟨hμ, h1Dt⟩, Metric.ball_subset_ball hrv1_f hq⟩))
    (hχR_at0 μ hμ) (hχRInv_01 μ hμ) (hχR_12 μ hμ)
    (fun s hs => hχRInv_23 μ hμ (1 - (s : ℂ)) (h1ms_Dt s hs))
    (fun s hs => hχR_rightinv μ hμ (1 - (s : ℂ)) (h1ms_Dt s hs))
    (hχR_leftinv μ hμ)
    (fun s hs q hq => hlamR_ne μ hμ (1 - (s : ℂ)) (h1ms_Dt s hs) q (Metric.ball_subset_ball hrv3_f hq))
    (fun q hq => hlamR_ne μ hμ 1 h1Dt q (Metric.ball_subset_ball hrv1_f hq))
    (fun q hq => hlamR_ne μ hμ 0 h0Dt q (Metric.ball_subset_ball hrv0_f hq))
    hS_zero1
  intro r qt hqt
  exact (hLeftInv0 r qt hqt).symm.trans (hInv0_zero r qt hqt)

/-- Step 11 of `h4b2b_normalized_generator`: universal joint piece holomorphy of `ψ1 μ (P μ)`. -/
private lemma h4b2b_normgen_joint_psi1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF4Inv : T_f_4_transport_inv_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_1 Ω_f Ω' : Set E_μ} {μ0 : E_μ}
    {r0 r_f r_src r_tgt r_rev r_inv r_w3 r_w2 r_v0 : ℝ}
    {Φ1 : E_μ → F1PhasePt → F1PhasePt} {ψ1 : E_μ → F1ZSym → F1ZSym}
    {φ_tot ψ_tot : ℂ → E_μ → H2ContactPt → H2ContactPt} {c_tot : ℂ → E_μ → H2ContactPt → ℂ}
    {H_tot : ℂ → E_μ → F1PhasePt → ℂ} {Φ_tot Ψ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt}
    {B_tot : E_μ → ℂ → F1ZSym} {φ_tot_op φ_tot_opInv : E_μ → F1ZSym → F1ZSym}
    {Φ_rev : ℂ → ℂ × E_μ → F1PhasePt → F1PhasePt}
    {W_1 U_u : E_μ → F1ZSym}
    (hΩ'f : Ω' ⊆ Ω_f) (hΩ'1_top : Ω' ⊆ Ω_1)
    (hrv0_w2 : r_v0 ≤ r_w2) (hrw2_w3 : r_w2 ≤ r_w3) (hrw3_inv : r_w3 ≤ r_inv)
    (hrinv_rev : r_inv ≤ r_rev) (hrrev_tgt : r_rev ≤ r_tgt) (hrtgt_src : r_tgt ≤ r_src)
    (hrsrc_f : r_src ≤ r_f) (hrv0_f : r_v0 ≤ r_f) (hrf_le_0 : r_f ≤ r0)
    (hφtot_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => φ_tot p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f))
    (hψtot_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => ψ_tot p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f))
    (hctot_ana : AnalyticOnNhd ℂ (fun p : ℂ × E_μ × H2ContactPt => c_tot p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f))
    (hctot_ne : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f, c_tot t μ x ≠ 0)
    (hφtot_at0 : ∀ μ ∈ Ω_f, ∀ x : H2ContactPt, φ_tot 0 μ x = x ∧ ψ_tot 0 μ x = x)
    (hφtot_inv : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
      ψ_tot t μ (φ_tot t μ x) = x ∧ φ_tot t μ (ψ_tot t μ x) = x)
    (hφtot_cont : ∀ t ∈ Metric.ball (0 : ℂ) (7 / 4), ∀ μ ∈ Ω_f, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_f,
      ∀ v : H2ContactPt, h2Alpha (φ_tot t μ x) (fderiv ℂ (φ_tot t μ) x v) = c_tot t μ x * h2Alpha x v)
    (hstep : ∀ (Ω_in : Set E_μ) (r_out : ℝ), IsOpen Ω_in → μ0 ∈ Ω_in → Ω_in ⊆ Ω_f → 0 < r_out → r_out ≤ r_f →
      ∃ (Ω_n : Set E_μ) (r_n : ℝ), IsOpen Ω_n ∧ μ0 ∈ Ω_n ∧ Ω_n ⊆ Ω_in ∧ 0 < r_n ∧ r_n ≤ r_out ∧
        ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω_n, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_n,
          φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧ ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_out)
    (hψ_src_f : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ z ∈ Metric.ball (0 : H2ContactPt) r_src,
      ψ_tot t μ z ∈ Metric.ball (0 : H2ContactPt) r_f)
    (hΦ_def : ∀ t μ q, Φ_tot t μ q = f1ContactSymplect (fun y => h2ToP9Pt (φ_tot t μ (p9ToH2Pt y))) (fun y => c_tot t μ (p9ToH2Pt y)) q)
    (hΨ_def : ∀ t μ z, Ψ_tot t μ z = f1ContactSymplect (fun y => h2ToP9Pt (ψ_tot t μ (p9ToH2Pt y))) (fun y => (c_tot t μ (ψ_tot t μ (p9ToH2Pt y)))⁻¹) z)
    (hH_def : ∀ t μ q, H_tot t μ q = ∑ i : Fin 3, (Φ_tot t μ q).2 i * deriv (fun τ => (Φ_tot τ μ q).1 i) t)
    (hFlow_all : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) (3 / 2)) Ω' (h2ConicTube 0 r_src) ∅ (h2ConicTube 0 r_f) H_tot Φ_tot Ψ_tot)
    (hB_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) (3 / 2) ×ˢ Ω') (h2ConicTube 0 r_f) (fun x : ℂ × E_μ => B_tot x.2 x.1))
    (hB_prin : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_f, f1Principal 1 (B_tot μ t) q = H_tot t μ q)
    (hLeftInv_tot : ∀ μ ∈ Ω', ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ q ∈ h2ConicTube 0 r_f,
      Φ_tot t μ q ∈ h2ConicTube 0 r_src → Ψ_tot t μ (Φ_tot t μ q) = q)
    (hΦ_tot_maps : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ {ra rb : ℝ}, rb ≤ r_f →
      (∀ x ∈ Metric.ball (0 : H2ContactPt) rb, φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra) →
      Set.MapsTo (Φ_tot t μ) (h2ConicTube 0 rb) (h2ConicTube 0 ra))
    (hΨ_tot_maps : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ {ra rb : ℝ}, rb ≤ r_f → ra ≤ r_f →
      (∀ x ∈ Metric.ball (0 : H2ContactPt) rb, ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra) →
      Set.MapsTo (Ψ_tot t μ) (h2ConicTube 0 rb) (h2ConicTube 0 ra))
    (hΦ_tot_eq_Φ1 : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_tgt, Φ_tot 1 μ q = Φ1 μ q)
    (hΦrev_eq_Ψ : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_rev, Φ_rev 1 (1, μ) q = Ψ_tot 1 μ q)
    (hφ_tot_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (φ_tot_op μ) (Φ_tot 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ h2ConicTube 0 r_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h2ConicTube 0 r_tgt →
        Set.MapsTo (Φ_tot 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_op μ P) (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m P 1))
    (hφ_tot_opInv_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_inv) (h2ConicTube 0 r_w3) (φ_tot_opInv μ) (Φ_rev 1 (1, μ)) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ h2ConicTube 0 r_inv →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h2ConicTube 0 r_w3 →
        Set.MapsTo (Φ_rev 1 (1, μ)) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_opInv μ P)
          (f4NormalTransportZ (fun s => f1ZSmul (-1) (B_tot μ (1 - s)))
            (f4RevPhi (fun τ => Φ_tot τ μ) (fun τ => Ψ_tot τ μ) 1)
            (f4RevPsi (fun τ => Φ_tot τ μ) (fun τ => Ψ_tot τ μ) 1) m P 1))
    (hψ1_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1 μ) (Φ1 μ))
    (hΘ1_auto : ∀ μ ∈ Ω', ∀ V : Set F1PhasePt, V ⊆ h2ConicTube 0 r_w3 → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (fun Q => φ_tot_opInv μ (ψ1 μ Q)) id)
    (hΘ1_diff : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_w3)
      (fun μ => f4CoordDiff (fun ν Q => φ_tot_opInv ν (ψ1 ν Q)) μ i))
    (hW1_def : ∀ μ, W_1 μ = f1EulerInnerUnit (f4CoordDiff (fun ν Q => φ_tot_opInv ν (ψ1 ν Q)) μ))
    (hW1_fam : f4FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_w3) W_1)
    (hW1_adj_ana : ∀ μ ∈ Ω', f1ZIsAnalytic 0 (h2ConicTube 0 r_w3) (f1ZAdjoint 0 (W_1 μ)))
    (hUu_fam : h2FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_w2) U_u)
    (hUuAdj_fam : h2FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_w2) (fun μ => φ_tot_op μ (f1ZAdjoint 0 (W_1 μ))))
    (hUu_adj_eq : ∀ μ ∈ Ω', f1ZEqOn (h2ConicTube 0 r_w2) (f1ZAdjoint 0 (U_u μ)) (φ_tot_op μ (f1ZAdjoint 0 (W_1 μ))))
    (hUu_def : ∀ μ, U_u μ = φ_tot_op μ (W_1 μ))
    {Ω_sub : Set E_μ} {r_in : ℝ}
    (hOsub : IsOpen Ω_sub) (hμsub : μ0 ∈ Ω_sub) (hΩsub : Ω_sub ⊆ Ω') (hrin_p : 0 < r_in) (hrin_le : r_in ≤ r_v0) :
    ∃ (Ω'' : Set E_μ) (r_out : ℝ),
      IsOpen Ω'' ∧ μ0 ∈ Ω'' ∧ Ω'' ⊆ Ω_sub ∧ 0 < r_out ∧ r_out ≤ r_in ∧
      (∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_out) (h2ConicTube 0 r_in)) ∧
      (∀ (m : ℤ) (P : E_μ → F1ZSym),
        h2FamilyIsAnalytic m Ω'' (h2ConicTube 0 r_in) P →
        ∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × F1PhasePt => ψ1 p.1 (P p.1) (m - (l : ℤ)) p.2.1 p.2.2)
          (Ω'' ×ˢ h2ConicTube 0 r_out)) := by
  let D_t : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  have hDt_sub : D_t ⊆ Metric.ball (0 : ℂ) (7 / 4) := fun t ht => by
    simp only [D_t, Metric.mem_ball, dist_zero_right] at ht ⊢; linarith
  have h0Dt : (0 : ℂ) ∈ D_t := Metric.mem_ball_self (by norm_num)
  have h1Dt : (1 : ℂ) ∈ D_t := by simp only [D_t, Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have hDt_star : f4IsStarTimeDom D_t := ⟨Metric.isOpen_ball, h0Dt, fun t ht σ hσ => by
    have hcv := (convex_ball (0 : ℂ) (3 / 2)) h0Dt ht (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
    simpa only [smul_zero, zero_add, Complex.real_smul] using hcv⟩
  let Θ_1 : E_μ → F1ZSym → F1ZSym := fun μ Q => φ_tot_opInv μ (ψ1 μ Q)
  let U_src := h2ConicTube 0 r_src
  let U_big := h2ConicTube 0 r_f
  let U_w3 := h2ConicTube 0 r_w3
  obtain ⟨Ωa, r_in1, hOa, hμa, hΩa_sub, hrin1_p, hrin1_in, hm_in1⟩ :=
    hstep Ω_sub r_in hOsub hμsub (hΩsub.trans hΩ'f) hrin_p (hrin_le.trans hrv0_f)
  obtain ⟨Ωb, r_in2, hOb, hμb, hΩb_sub, hrin2_p, hrin2_in1, hm_in2⟩ :=
    hstep Ωa r_in1 hOa hμa (hΩa_sub.trans (hΩsub.trans hΩ'f)) hrin1_p (hrin1_in.trans (hrin_le.trans hrv0_f))
  obtain ⟨Ω'', r_out, hO'', hμ'', hΩ''_sub, hrout_p, hrout_in2, hm_out⟩ :=
    hstep Ωb r_in2 hOb hμb (hΩb_sub.trans (hΩa_sub.trans (hΩsub.trans hΩ'f))) hrin2_p
      (hrin2_in1.trans (hrin1_in.trans (hrin_le.trans hrv0_f)))
  have hΩ''_b : Ω'' ⊆ Ωb := hΩ''_sub
  have hΩ''_a : Ω'' ⊆ Ωa := hΩ''_b.trans hΩb_sub
  have hΩ''_osub : Ω'' ⊆ Ω_sub := hΩ''_a.trans hΩa_sub
  have hΩ''_sub' : Ω'' ⊆ Ω' := hΩ''_osub.trans hΩsub
  have hrin_w2 : r_in ≤ r_w2 := hrin_le.trans hrv0_w2
  have hrin_w3 : r_in ≤ r_w3 := hrin_w2.trans hrw2_w3
  have hrin_inv : r_in ≤ r_inv := hrin_w3.trans hrw3_inv
  have hrin_rev : r_in ≤ r_rev := hrin_inv.trans hrinv_rev
  have hrin_tgt : r_in ≤ r_tgt := hrin_rev.trans hrrev_tgt
  have hrin_src : r_in ≤ r_src := hrin_tgt.trans hrtgt_src
  have hrin_f : r_in ≤ r_f := hrin_src.trans hrsrc_f
  have hrin1_f : r_in1 ≤ r_f := hrin1_in.trans hrin_f
  have hrin2_in : r_in2 ≤ r_in := hrin2_in1.trans hrin1_in
  have hrin2_f : r_in2 ≤ r_f := hrin2_in.trans hrin_f
  have hrout_in : r_out ≤ r_in := hrout_in2.trans hrin2_in
  have hrout_f : r_out ≤ r_f := hrout_in.trans hrin_f
  let U_in := h2ConicTube 0 r_in
  let U_in1 := h2ConicTube 0 r_in1
  let U_in2 := h2ConicTube 0 r_in2
  let U_out := h2ConicTube 0 r_out
  have hΦ1_out_in2 : ∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) U_out U_in2 := fun μ hμ q hq => by
    rw [← hΦ_tot_eq_Φ1 μ (hΩ''_sub' hμ) q ⟨hq.1, hq.2.trans_le (hrout_in.trans hrin_tgt)⟩]
    exact hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1) hq
  have hΦ1_in1_in : ∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) U_in1 U_in := fun μ hμ q hq => by
    rw [← hΦ_tot_eq_Φ1 μ (hΩ''_sub' hμ) q ⟨hq.1, hq.2.trans_le (hrin1_in.trans hrin_tgt)⟩]
    exact hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrin1_f (fun x hx => (hm_in1 1 h1Dt μ (hΩ''_a hμ) x hx).1) hq
  have hΨ1_in2_in1 : ∀ μ ∈ Ω'', Set.MapsTo (Ψ_tot 1 μ) U_in2 U_in1 := fun μ hμ q hq =>
    hΨ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrin2_f hrin1_f (fun x hx => (hm_in2 1 h1Dt μ (hΩ''_b hμ) x hx).2) hq
  refine ⟨Ω'', r_out, hO'', hμ'', hΩ''_osub, hrout_p, hrout_in,
    fun μ hμ q hq => ⟨(hΦ1_out_in2 μ hμ hq).1, (hΦ1_out_in2 μ hμ hq).2.trans_le hrin2_in⟩, ?_⟩
  have hΦ_eq_fn : (fun t μ q => f1ContactSymplect (fun y => h2ToP9Pt (φ_tot t μ (p9ToH2Pt y))) (fun y => c_tot t μ (p9ToH2Pt y)) q) = Φ_tot :=
    funext fun t => funext fun μ => funext fun q => (hΦ_def t μ q).symm
  have hΨ_eq_fn : (fun t μ z => f1ContactSymplect (fun y => h2ToP9Pt (ψ_tot t μ (p9ToH2Pt y))) (fun y => (c_tot t μ (ψ_tot t μ (p9ToH2Pt y)))⁻¹) z) = Ψ_tot :=
    funext fun t => funext fun μ => funext fun z => (hΨ_def t μ z).symm
  have hH_eq_fn : (fun t μ q => ∑ i : Fin 3, (Φ_tot t μ q).2 i * deriv (fun τ => (Φ_tot τ μ q).1 i) t) = H_tot :=
    funext fun t => funext fun μ => funext fun q => (hH_def t μ q).symm
  have hFlow_in : f4IsClassicalTubeFlow D_t Ω'' U_in U_in1 U_big H_tot Φ_tot Ψ_tot := by
    have h0 := (h2_contactPath_isClassicalTubeFlow hF6 hDt_star hO'' hrin1_f
      (hφtot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f (hΩ''_sub' hp.2.1), hp.2.2⟩)
      (hψtot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f (hΩ''_sub' hp.2.1), Metric.ball_subset_ball hrin_f hp.2.2⟩)
      (hctot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f (hΩ''_sub' hp.2.1), hp.2.2⟩)
      (fun t ht μ hμ x hx => hctot_ne t (hDt_sub ht) μ (hΩ'f (hΩ''_sub' hμ)) x hx)
      (fun μ hμ x _ => (hφtot_at0 μ (hΩ'f (hΩ''_sub' hμ)) x).1)
      (fun μ hμ x _ => (hφtot_at0 μ (hΩ'f (hΩ''_sub' hμ)) x).2)
      (fun t ht μ hμ x hx => ⟨(hm_in1 t ht μ (hΩ''_a hμ) x hx).1,
        (hφtot_inv t (hDt_sub ht) μ (hΩ'f (hΩ''_sub' hμ)) x (Metric.ball_subset_ball hrin1_f hx)).1⟩)
      (fun t ht μ hμ z hz => ⟨hψ_src_f t ht μ (hΩ''_sub' hμ) z (Metric.ball_subset_ball hrin_src hz),
        (hφtot_inv t (hDt_sub ht) μ (hΩ'f (hΩ''_sub' hμ)) z (Metric.ball_subset_ball hrin_f hz)).2⟩)
      (fun t ht μ hμ x hx v => hφtot_cont t (hDt_sub ht) μ (hΩ'f (hΩ''_sub' hμ)) x hx v)).1
    rwa [hΦ_eq_fn, hΨ_eq_fn, hH_eq_fn] at h0
  have hB_fam_in : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω'') U_big (fun x : ℂ × E_μ => B_tot x.2 x.1) :=
    ⟨⟨hDt_star.1.prod hO'', (h2_conicTube_basics 0 r_f).1, (h2_conicTube_basics 0 r_f).2.1,
      fun x hx => hB_fam.1.2.2.2.1 x ⟨hx.1, hΩ''_sub' hx.2⟩,
      fun r => ⟨(hB_fam.1.2.2.2.2 r).1.mono fun _ hp => ⟨⟨hp.1.1, hΩ''_sub' hp.1.2⟩, hp.2⟩,
        fun x hx => (hB_fam.1.2.2.2.2 r).2 x ⟨hx.1, hΩ''_sub' hx.2⟩⟩⟩,
     fun S K hS hSs hK hKs => hB_fam.2 S K hS (hSs.trans fun _ h => ⟨h.1, hΩ''_sub' h.2⟩) hK hKs⟩
  have hF4_in := (hF4Inv.1 E_μ D_t Ω'' U_in U_in1 U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t)
    hFlow_in hB_fam_in (fun t ht μ hμ => hB_prin t ht μ (hΩ''_sub' hμ))).2.2
  have hF8_in2 := (hF8.2.2.2.2.2.2 E_μ Ω'' U_in2 Θ_1 hO''
    (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => h.1)
    (fun ν hν V hVs hVo hVc => hΘ1_auto ν (hΩ''_sub' hν) V
      (hVs.trans fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_w3)⟩) hVo hVc)
    (fun i => ⟨⟨hO'', (h2_conicTube_basics 0 r_in2).1, (h2_conicTube_basics 0 r_in2).2.1,
        fun ν hν d hd q hq => (hΘ1_diff i).1.2.2.2.1 ν (hΩ''_sub' hν) d hd q ⟨hq.1, hq.2.trans_le (hrin2_in.trans hrin_w3)⟩,
        fun r => ⟨fun x hx => ((hΘ1_diff i).1.2.2.2.2 r).1 x ⟨hΩ''_sub' hx.1, hx.2.1, hx.2.2.trans_le (hrin2_in.trans hrin_w3)⟩,
          fun ν hν q hq c hc => ((hΘ1_diff i).1.2.2.2.2 r).2 ν (hΩ''_sub' hν) q ⟨hq.1, hq.2.trans_le (hrin2_in.trans hrin_w3)⟩ c hc⟩⟩,
      fun S K hS hSs hK hKs => (hΘ1_diff i).2 S K hS (hSs.trans hΩ''_sub') hK
        (hKs.trans fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_w3)⟩)⟩)).2.2.1
  have hFlow_in2_empty : f4IsClassicalTubeFlow D_t Ω'' U_in2 ∅ U_big H_tot Φ_tot Ψ_tot := by
    rcases hFlow_in with ⟨h1, h2, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, (h2_conicTube_basics 0 r_in2).1, (h2_conicTube_basics 0 r_in2).2.1, isOpen_empty, fun _ h => h.elim,
      h7, h8, Set.empty_subset _, h10, h11, h12,
      h13.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans_le hrin2_in⟩,
      fun _ _ _ _ _ h => h.elim,
      fun t ht ν hν z hz => h15 t ht ν hν z ⟨hz.1, hz.2.trans_le hrin2_in⟩, h16,
      fun ν hν z hz => h17 ν hν z ⟨hz.1, hz.2.trans_le hrin2_in⟩, h18,
      fun t ht ν hν z hz => h19 t ht ν hν z ⟨hz.1, hz.2.trans_le hrin2_in⟩, h20⟩
  have hT6_in2 := hF6.2.2.2.1 E_μ D_t Ω'' U_in2 U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t)
    hFlow_in2_empty (fun t ht ν hν q hq hΦ => hLeftInv_tot ν (hΩ''_sub' hν) t ht q hq
      ⟨hΦ.1, hΦ.2.trans_le (hrin2_in.trans hrin_src)⟩)
    hB_fam_in (fun t ht μ hμ => hB_prin t ht μ (hΩ''_sub' hμ))
  intro m P hP_fam l
  have hP_in2_fam : h2FamilyIsAnalytic m Ω'' U_in2 P :=
    ⟨⟨hO'', (h2_conicTube_basics 0 r_in2).1, (h2_conicTube_basics 0 r_in2).2.1,
      fun μ hμ d hd q hq => hP_fam.1.2.2.2.1 μ hμ d hd q ⟨hq.1, hq.2.trans_le hrin2_in⟩,
      fun r => ⟨fun x hx => (hP_fam.1.2.2.2.2 r).1 x ⟨hx.1, hx.2.1, hx.2.2.trans_le hrin2_in⟩,
        fun μ hμ q hq c hc => (hP_fam.1.2.2.2.2 r).2 μ hμ q ⟨hq.1, hq.2.trans_le hrin2_in⟩ c hc⟩⟩,
     fun S K hS hSs hK hKs => hP_fam.2 S K hS hSs hK (hKs.trans fun _ h => ⟨h.1, h.2.trans_le hrin2_in⟩)⟩
  have hQ_out_fam := hT6_in2.1 E_μ m Ω'' (fun _ => 1) id U_out P hO'' analyticOnNhd_const analyticOnNhd_id
    (fun μ hμ => ⟨h1Dt, hμ⟩) (h2_conicTube_basics 0 r_out).1 (h2_conicTube_basics 0 r_out).2.1
    (fun _ h => ⟨h.1, h.2.trans_le hrout_f⟩)
    (fun μ hμ q hq => hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1) hq)
    hP_in2_fam
  have hφP_out_piece : ∀ k : ℕ, AnalyticOnNhd ℂ
      (fun x : E_μ × F1PhasePt => φ_tot_op x.1 (P x.1) (m - (k : ℤ)) x.2.1 x.2.2) (Ω'' ×ˢ U_out) := fun k x hx => by
    have hEq : ∀ μ ∈ Ω'', f1ZEqOn U_out (φ_tot_op μ (P μ))
        (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m (P μ) 1) := fun μ hμ =>
      (hφ_tot_spec μ (hΩ''_sub' hμ)).2 U_in2 U_out m (P μ)
        (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_src)⟩)
        (h2_conicTube_basics 0 r_out).1 (h2_conicTube_basics 0 r_out).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrout_in.trans hrin_tgt)⟩)
        (hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1))
        (h4b2b_f1ZIsAnalytic_of_family hP_in2_fam hμ)
    exact ((hQ_out_fam.1.2.2.2.2 k).1 x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω'' ×ˢ U_out, (hO''.prod (h2_conicTube_basics 0 r_out).1).mem_nhds hx, fun z hz => (hEq z.1 hz.1 _ z.2 hz.2).symm⟩)
  have hUu_out_piece : ∀ k : ℕ, AnalyticOnNhd ℂ
      (fun x : E_μ × F1PhasePt => U_u x.1 (0 - (k : ℤ)) x.2.1 x.2.2) (Ω'' ×ˢ U_out) := fun k x hx =>
    (hUu_fam.1.2.2.2.2 k).1 x ⟨hΩ''_sub' hx.1, hx.2.1, hx.2.2.trans_le (hrout_in.trans hrin_w2)⟩
  have hUadj_out_piece : ∀ k : ℕ, AnalyticOnNhd ℂ
      (fun x : E_μ × F1PhasePt => f1ZAdjoint 0 (U_u x.1) (0 - (k : ℤ)) x.2.1 x.2.2) (Ω'' ×ˢ U_out) := fun k x hx =>
    ((hUuAdj_fam.1.2.2.2.2 k).1 x ⟨hΩ''_sub' hx.1, hx.2.1, hx.2.2.trans_le (hrout_in.trans hrin_w2)⟩).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ω'' ×ˢ U_out, (hO''.prod (h2_conicTube_basics 0 r_out).1).mem_nhds hx,
          fun z hz => (hUu_adj_eq z.1 (hΩ''_sub' hz.1) _ z.2 ⟨hz.2.1, hz.2.2.trans_le (hrout_in.trans hrin_w2)⟩).symm⟩)
  have hProd1 := h4b2b_joint_f1ZProd_ana (U := U_out) (m := 0) (n := m)
    (A := U_u) (B := fun μ => φ_tot_op μ (P μ)) hO'' (h2_conicTube_basics 0 r_out).1 hUu_out_piece hφP_out_piece
  have hProd2 := h4b2b_joint_f1ZProd_ana (U := U_out) (m := m) (n := 0)
    (A := fun μ => f1ZProd 0 m (U_u μ) (φ_tot_op μ (P μ))) (B := fun μ => f1ZAdjoint 0 (U_u μ))
    hO'' (h2_conicTube_basics 0 r_out).1 (fun k => by simpa only [zero_add] using hProd1 k) hUadj_out_piece
  have hψ1_ad_out : ∀ μ ∈ Ω'',
      f1ZEqOn U_out (ψ1 μ (P μ))
        (f1ZProd m 0 (f1ZProd 0 m (U_u μ) (φ_tot_op μ (P μ))) (f1ZAdjoint 0 (U_u μ))) := by
    intro μ hμ
    have hP_in := h4b2b_f1ZIsAnalytic_of_family hP_fam hμ
    have hP_in2 := h4b2b_f1ZIsAnalytic_of_family hP_in2_fam hμ
    have hψ1P_in1 : f1ZIsAnalytic m U_in1 (ψ1 μ (P μ)) :=
      ((hψ1_sh μ (hΩ'1_top (hΩ''_sub' hμ)) U_in U_in1
        (h2_conicTube_basics 0 r_in).1 (h2_conicTube_basics 0 r_in).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin_f.trans hrf_le_0)⟩)
        (h2_conicTube_basics 0 r_in1).1 (h2_conicTube_basics 0 r_in1).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin1_f.trans hrf_le_0)⟩)
        (hΦ1_in1_in μ hμ)).2.2.2.2.1 m (P μ) hP_in).1
    have hΦrev_in2 : Set.MapsTo (Φ_rev 1 (1, μ)) U_in2 U_in1 := fun q hq => by
      rw [hΦrev_eq_Ψ μ (hΩ''_sub' hμ) q ⟨hq.1, hq.2.trans_le (hrin2_in.trans hrin_rev)⟩]
      exact hΨ1_in2_in1 μ hμ hq
    have hQrev_eq : f1ZEqOn U_in2 (φ_tot_opInv μ (ψ1 μ (P μ)))
        (f4NormalTransportZ (fun s => f1ZSmul (-1) (B_tot μ (1 - s)))
          (f4RevPhi (fun τ => Φ_tot τ μ) (fun τ => Ψ_tot τ μ) 1)
          (f4RevPsi (fun τ => Φ_tot τ μ) (fun τ => Ψ_tot τ μ) 1) m (ψ1 μ (P μ)) 1) :=
      (hφ_tot_opInv_spec μ (hΩ''_sub' hμ)).2 U_in1 U_in2 m (ψ1 μ (P μ))
        (h2_conicTube_basics 0 r_in1).1 (h2_conicTube_basics 0 r_in1).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin1_in.trans hrin_inv)⟩)
        (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_w3)⟩)
        hΦrev_in2 hψ1P_in1
    have hQrev_ana : f1ZIsAnalytic m U_in2 (φ_tot_opInv μ (ψ1 μ (P μ))) :=
      ((hφ_tot_opInv_spec μ (hΩ''_sub' hμ)).1 U_in1 U_in2
        (h2_conicTube_basics 0 r_in1).1 (h2_conicTube_basics 0 r_in1).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin1_in.trans hrin_inv)⟩)
        (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_w3)⟩)
        hΦrev_in2).2.2.2.2.1 m (ψ1 μ (P μ)) hψ1P_in1 |>.1
    have hInv_out : f1ZEqOn U_out (φ_tot_op μ (φ_tot_opInv μ (ψ1 μ (P μ)))) (ψ1 μ (P μ)) := by
      have h1 := hF4_in m 1 μ U_in2 U_out (ψ1 μ (P μ)) h1Dt hμ
        (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrin2_in⟩)
        (h2_conicTube_basics 0 r_out).1 (h2_conicTube_basics 0 r_out).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrout_in2.trans hrin2_in1)⟩)
        (hΨ1_in2_in1 μ hμ)
        (hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1)) hψ1P_in1
      have h2 := (hφ_tot_spec μ (hΩ''_sub' hμ)).2 U_in2 U_out m (φ_tot_opInv μ (ψ1 μ (P μ)))
        (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_src)⟩)
        (h2_conicTube_basics 0 r_out).1 (h2_conicTube_basics 0 r_out).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrout_in.trans hrin_tgt)⟩)
        (hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1)) hQrev_ana
      intro d q hq
      have hΦ_cont_all : ∀ t ∈ D_t, ContinuousOn (Φ_tot t μ) U_big := fun t ht =>
        hFlow_all.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
          (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun z hz => ⟨ht, hΩ''_sub' hμ, hz⟩)
      have hcongr := h4b2_f4NormalTransportZ_congr_at (W := U_in2) (D_src := U_src) (U_big := U_big) (B := B_tot μ) (m := m)
        hDt_star h1Dt
        (h2_conicTube_basics 0 r_in2).1 (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_src)⟩)
        (hΦ_cont_all 1 h1Dt) (h2_conicTube_basics 0 r_f).1 ⟨hq.1, hq.2.trans_le hrout_f⟩
        (hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1) hq)
        (fun τ hτ => ⟨hΦ_cont_all τ hτ, fun z hz => hFlow_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ μ (hΩ''_sub' hμ) z hz⟩)
        hQrev_eq d
      exact (h2 d q hq).trans (hcongr.trans (h1 d q hq))
    have hloc_out := (hφ_tot_spec μ (hΩ''_sub' hμ)).1 U_in2 U_out
      (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_src)⟩)
      (h2_conicTube_basics 0 r_out).1 (h2_conicTube_basics 0 r_out).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrout_in.trans hrin_tgt)⟩)
      (hΦ_tot_maps 1 h1Dt μ (hΩ''_sub' hμ) hrout_f (fun x hx => (hm_out 1 h1Dt μ hμ x hx).1))
    have hW1_in2 : f1ZIsAnalytic 0 U_in2 (W_1 μ) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1
        (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_w3)⟩) (h4b2b_f1ZIsAnalytic_of_family hW1_fam (hΩ''_sub' hμ))
    have hW1adj_in2 : f1ZIsAnalytic 0 U_in2 (f1ZAdjoint 0 (W_1 μ)) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_in2).1 (h2_conicTube_basics 0 r_in2).2.1
        (fun _ h => ⟨h.1, h.2.trans_le (hrin2_in.trans hrin_w3)⟩) (hW1_adj_ana μ (hΩ''_sub' hμ))
    have hΘP := (hF8_in2 μ hμ).2.2.2.2.1 m (P μ) hP_in2
    dsimp only [Θ_1] at hΘP
    rw [← hW1_def μ] at hΘP
    intro d q hq
    have h1 := (hInv_out d q hq).symm
    have h2 := hloc_out.1 _ _ hΘP d q hq
    have h3 := hloc_out.2.2.2.2.2.1 m 0 (f1ZProd 0 m (W_1 μ) (P μ)) (f1ZAdjoint 0 (W_1 μ))
      (by simpa only [zero_add] using h4b2c_f1ZIsAnalytic_prod hA hW1_in2 hP_in2) hW1adj_in2 d q hq
    have h4 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_out).1 m 0
      (hloc_out.2.2.2.2.2.1 0 m (W_1 μ) (P μ) hW1_in2 hP_in2)
      (fun deg w hw => (hUu_adj_eq μ (hΩ''_sub' hμ) deg w ⟨hw.1, hw.2.trans_le (hrout_in.trans hrin_w2)⟩).symm) d q hq
    rw [← hUu_def μ] at h4
    exact h1.trans (h2.trans (h3.trans h4))
  intro x hx
  have hP2' : AnalyticAt ℂ (fun x : E_μ × F1PhasePt =>
      f1ZProd m 0 (f1ZProd 0 m (U_u x.1) (φ_tot_op x.1 (P x.1))) (f1ZAdjoint 0 (U_u x.1)) (m - (l : ℤ)) x.2.1 x.2.2) x := by
    simpa only [add_zero] using hProd2 l x hx
  exact hP2'.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ω'' ×ˢ U_out, (hO''.prod (h2_conicTube_basics 0 r_out).1).mem_nhds hx, fun z hz => (hψ1_ad_out z.1 hz.1 (m - (l : ℤ)) z.2 hz.2).symm⟩)

/-- Step 7b helper for `h4b2b_normalized_generator`: reverse tube flow, sheaf-local inverse
transport `φ_tot_opInv`, exact right inverse `φ_tot_op ∘ φ_tot_opInv = id` on `U_w2`, and
degree-0 family preservation from `U_inv` to `U_w3`. -/
private lemma h4b2b_normgen_rev_setup
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF4Inv : T_f_4_transport_inv_v1)
    (hF6 : T_f_6_tube_transport_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω' : Set E_μ} {r_f r_src r_tgt r_rev r_inv r_w3 r_w2 : ℝ}
    {H_tot : ℂ → E_μ → F1PhasePt → ℂ}
    {Φ_tot Ψ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt}
    {B_tot : E_μ → ℂ → F1ZSym}
    {Φ1Inv : E_μ → F1PhasePt → F1PhasePt}
    (hO' : IsOpen Ω')
    (hrtgt_src : r_tgt ≤ r_src) (hrtgt_f : r_tgt ≤ r_f) (hrrev_f : r_rev ≤ r_f)
    (hrinv_tgt : r_inv ≤ r_tgt) (hrw3_rev : r_w3 ≤ r_rev) (hrw3_tgt : r_w3 ≤ r_tgt)
    (hrw2_inv : r_w2 ≤ r_inv) (hrw2_tgt : r_w2 ≤ r_tgt) (hrw2_f : r_w2 ≤ r_f)
    (hDt_star : f4IsStarTimeDom (Metric.ball (0 : ℂ) (3 / 2)))
    (hFlow_all : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) (3 / 2)) Ω' (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (h2ConicTube 0 r_f) H_tot Φ_tot Ψ_tot)
    (hFlow_inv : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) (3 / 2)) Ω' (h2ConicTube 0 r_rev) (h2ConicTube 0 r_inv) (h2ConicTube 0 r_f) H_tot Φ_tot Ψ_tot)
    (hB_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) (3 / 2) ×ˢ Ω') (h2ConicTube 0 r_f) (fun p : ℂ × E_μ => B_tot p.2 p.1))
    (hB_prin : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_f, f1Principal 1 (B_tot μ t) q = H_tot t μ q)
    (hB_skew : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', f1ZEqOn (h2ConicTube 0 r_f) (f1ZAdjoint 1 (B_tot μ t)) (f1ZSmul (-1) (B_tot μ t)))
    (hΨ_maps_rev_tgt : ∀ a ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', Set.MapsTo (Ψ_tot a μ) (h2ConicTube 0 r_rev) (h2ConicTube 0 r_tgt))
    (hΦ_maps_inv_rev : ∀ a ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', Set.MapsTo (Φ_tot a μ) (h2ConicTube 0 r_inv) (h2ConicTube 0 r_rev))
    (hΨ_maps_w3_inv : ∀ μ ∈ Ω', Set.MapsTo (Ψ_tot 1 μ) (h2ConicTube 0 r_w3) (h2ConicTube 0 r_inv))
    (hΦ_maps_w2_w3 : ∀ μ ∈ Ω', Set.MapsTo (Φ_tot 1 μ) (h2ConicTube 0 r_w2) (h2ConicTube 0 r_w3))
    (hΨ_tot_eq_Φ1Inv : ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 r_rev, Ψ_tot 1 μ z = Φ1Inv μ z)
    (hφ_tot_spec : ∀ μ ∈ Ω',
      let φ_tot_op := h4TransportSheaf (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) 1
      f1IsSheafLocalOpMap (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) φ_tot_op (Φ_tot 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ h2ConicTube 0 r_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h2ConicTube 0 r_tgt →
        Set.MapsTo (Φ_tot 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_op P) (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m P 1)) :
    let U_src := h2ConicTube 0 r_src
    let U_tgt := h2ConicTube 0 r_tgt
    let U_rev := h2ConicTube 0 r_rev
    let U_inv := h2ConicTube 0 r_inv
    let U_w3 := h2ConicTube 0 r_w3
    let U_w2 := h2ConicTube 0 r_w2
    let φ_tot_op : E_μ → F1ZSym → F1ZSym := fun μ =>
      h4TransportSheaf U_src U_tgt (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) 1
    let Φ_rev : ℂ → (ℂ × E_μ) → F1PhasePt → F1PhasePt := fun s x q =>
      f4RevPhi (fun τ => Φ_tot τ x.2) (fun τ => Ψ_tot τ x.2) x.1 s q
    let Ψ_rev : ℂ → (ℂ × E_μ) → F1PhasePt → F1PhasePt := fun s x z =>
      f4RevPsi (fun τ => Φ_tot τ x.2) (fun τ => Ψ_tot τ x.2) x.1 s z
    let B_rev : ℂ → (ℂ × E_μ) → F1ZSym := fun s x => f1ZSmul (-1) (B_tot x.2 (x.1 - s))
    let φ_tot_opInv : E_μ → F1ZSym → F1ZSym := fun μ =>
      h4TransportSheaf U_inv U_w3 (fun s => B_rev s (1, μ)) (fun s => Φ_rev s (1, μ)) (fun s => Ψ_rev s (1, μ)) 1
    (∀ μ ∈ Ω', ∀ q ∈ U_rev, Φ_rev 1 (1, μ) q = Φ1Inv μ q) ∧
    (∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) U_w3 U_inv) ∧
    (∀ μ ∈ Ω',
      f1IsSheafLocalOpMap U_inv U_w3 (φ_tot_opInv μ) (Φ_rev 1 (1, μ)) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_inv →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_w3 →
        Set.MapsTo (Φ_rev 1 (1, μ)) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_opInv μ P) (f4NormalTransportZ (fun s => B_rev s (1, μ))
          (fun s => Φ_rev s (1, μ)) (fun s => Ψ_rev s (1, μ)) m P 1)) ∧
    (∀ μ ∈ Ω', ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U_inv Q →
      f1ZEqOn U_w2 (φ_tot_op μ (φ_tot_opInv μ Q)) Q) ∧
    (∀ Q : E_μ → F1ZSym, h2FamilyIsAnalytic 0 Ω' U_inv Q →
      h2FamilyIsAnalytic 0 Ω' U_w3 (fun μ => φ_tot_opInv μ (Q μ))) := by
  intro U_src U_tgt U_rev U_inv U_w3 U_w2 φ_tot_op Φ_rev Ψ_rev B_rev φ_tot_opInv
  let D_t : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  let U_big := h2ConicTube 0 r_f
  have h1Dt : (1 : ℂ) ∈ D_t := by simp only [D_t, Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have hRevFlow := hF6.2.2.2.2.1 E_μ (3 / 2 : ℝ) Ω' U_big U_src U_rev U_tgt U_inv U_inv
    H_tot Φ_tot Ψ_tot (1 : ℂ) hFlow_all hFlow_inv hΨ_maps_rev_tgt
    (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1
    (fun _ h => ⟨h.1, h.2.trans_le hrinv_tgt⟩) hΦ_maps_inv_rev h1Dt
  let δ_a : ℝ := ((3 / 2 : ℝ) - ‖(1 : ℂ)‖) / 4
  let D_s : Set ℂ := {s : ℂ | ∃ σ ∈ Set.Icc (0 : ℝ) 1, ‖s - (σ : ℂ) * (1 : ℂ)‖ < ((3 / 2 : ℝ) - ‖(1 : ℂ)‖) / 2}
  let H_rev : ℂ → (ℂ × E_μ) → F1PhasePt → ℂ := fun s x q => -(H_tot (x.1 - s) x.2 q)
  have h1Ds : (1 : ℂ) ∈ D_s := ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  have h1Ba : (1 : ℂ) ∈ Metric.ball (1 : ℂ) δ_a := Metric.mem_ball_self (by dsimp only [δ_a]; norm_num)
  have hSub_mem_Dt : ∀ s ∈ D_s, ∀ a ∈ Metric.ball (1 : ℂ) δ_a, a - s ∈ D_t := fun s hs a ha => by
    obtain ⟨σ, hσ, hsn⟩ := hs
    simp only [Metric.mem_ball, dist_eq_norm, norm_one, mul_one] at ha hsn
    simp only [D_t, Metric.mem_ball, dist_zero_right]
    have hsplit : a - s = (a - 1) + ((1 - σ : ℝ) : ℂ) - (s - (σ : ℂ)) := by push_cast; ring
    rw [hsplit]
    have h1 : ‖(a - 1) + ((1 - σ : ℝ) : ℂ) - (s - (σ : ℂ))‖ ≤
        ‖a - 1‖ + ‖((1 - σ : ℝ) : ℂ)‖ + ‖s - (σ : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 : ‖((1 - σ : ℝ) : ℂ)‖ = 1 - σ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hσ.2)]
    dsimp only [δ_a] at ha; norm_num at ha hsn
    linarith [hσ.1]
  have hBrev_fam : f4FamilyIsAnalytic 1 (D_s ×ˢ (Metric.ball (1 : ℂ) δ_a ×ˢ Ω')) U_tgt
      (fun x : ℂ × (ℂ × E_μ) => B_rev x.1 x.2) := by
    refine ⟨⟨hRevFlow.1.1.1.prod (Metric.isOpen_ball.prod hO'), (h2_conicTube_basics 0 r_tgt).1,
      (h2_conicTube_basics 0 r_tgt).2.1,
      fun x hx d hd q hq => by
        have h0 := hB_fam.1.2.2.2.1 (x.2.1 - x.1, x.2.2) ⟨hSub_mem_Dt x.1 hx.1 x.2.1 hx.2.1, hx.2.2⟩ d hd q
          ⟨hq.1, hq.2.trans_le hrtgt_f⟩
        dsimp only [B_rev, f1ZSmul] at h0 ⊢
        rw [h0, mul_zero],
      fun r => ⟨fun p hp => by
        have hcomp := AnalyticAt.comp (f := fun z : (ℂ × (ℂ × E_μ)) × F1PhasePt => ((z.1.2.1 - z.1.1, z.1.2.2), z.2))
          ((hB_fam.1.2.2.2.2 r).1 ((p.1.2.1 - p.1.1, p.1.2.2), p.2)
            ⟨⟨hSub_mem_Dt p.1.1 hp.1.1 p.1.2.1 hp.1.2.1, hp.1.2.2⟩, hp.2.1, hp.2.2.trans_le hrtgt_f⟩)
          (h2_analyticAt_prod
            (h2_analyticAt_prod (((analyticAt_fst.comp analyticAt_snd).comp analyticAt_fst).sub (analyticAt_fst.comp analyticAt_fst))
              ((analyticAt_snd.comp analyticAt_snd).comp analyticAt_fst)) analyticAt_snd)
        exact analyticAt_const.mul hcomp,
        fun x hx q hq c hc => by
          have h1 := (hB_fam.1.2.2.2.2 r).2 (x.2.1 - x.1, x.2.2) ⟨hSub_mem_Dt x.1 hx.1 x.2.1 hx.2.1, hx.2.2⟩ q
            ⟨hq.1, hq.2.trans_le hrtgt_f⟩ c hc
          dsimp only [f1ZPiece, B_rev, f1ZSmul] at h1 ⊢
          rw [h1]; ring⟩⟩,
      fun S K hS hSsub hK hKsub => ?_⟩
    let g : ℂ × (ℂ × E_μ) → ℂ × E_μ := fun x => (x.2.1 - x.1, x.2.2)
    have hg_cont : Continuous g := ((continuous_fst.comp continuous_snd).sub continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    obtain ⟨M, A, hM, hA0, hG⟩ := hB_fam.2 (g '' S) K (hS.image hg_cont)
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hSub_mem_Dt x.1 (hSsub hx).1 x.2.1 (hSsub hx).2.1, (hSsub hx).2.2⟩)
      hK (hKsub.trans fun _ h => ⟨h.1, h.2.trans_le hrtgt_f⟩)
    exact ⟨M, A, hM, hA0, fun x hx => ⟨hM, hA0, fun r q hq => by
      have h1 := (hG (g x) ⟨x, hx, rfl⟩).2.2 r q hq
      simpa [f1ToDrop, B_rev, f1ZSmul] using h1⟩⟩
  have hBrev_prin : ∀ s ∈ D_s, ∀ x ∈ Metric.ball (1 : ℂ) δ_a ×ˢ Ω', ∀ q ∈ U_tgt,
      f1Principal 1 (B_rev s x) q = H_rev s x q := fun s hs x hx q hq => by
    simp only [f1Principal, B_rev, f1ZSmul, H_rev, neg_one_mul]
    rw [show B_tot x.2 (x.1 - s) 1 q.1 q.2 = H_tot (x.1 - s) x.2 q from
      hB_prin (x.1 - s) (hSub_mem_Dt s hs x.1 hx.1) x.2 hx.2 q ⟨hq.1, hq.2.trans_le hrtgt_f⟩]
  have hBrev_skew : ∀ s ∈ D_s, ∀ x ∈ Metric.ball (1 : ℂ) δ_a ×ˢ Ω',
      f1ZEqOn U_tgt (f1ZAdjoint 1 (B_rev s x)) (f1ZSmul (-1) (B_rev s x)) := fun s hs x hx d q hq => by
    have hsk := hB_skew (x.1 - s) (hSub_mem_Dt s hs x.1 hx.1) x.2 hx.2
    have hsm : f1ZAdjoint 1 (f1ZSmul (-1) (B_tot x.2 (x.1 - s))) d q.1 q.2 =
        (-1 : ℂ) * f1ZAdjoint 1 (B_tot x.2 (x.1 - s)) d q.1 q.2 := by
      have h1 : ∀ k y p, f1DropAdjoint (fun r y' p' => (-1 : ℂ) * f1ToDrop 1 (B_tot x.2 (x.1 - s)) r y' p') k y p =
          (-1 : ℂ) * f1DropAdjoint (f1ToDrop 1 (B_tot x.2 (x.1 - s))) k y p := by
        intro k y p
        have hlin : ∀ (α : Fin 3 → ℕ) (f : F1PhasePt → ℂ),
            f1IterP α (f1IterY α (f1NegMom (fun z => (-1 : ℂ) * f z))) (y, p) =
              (-1 : ℂ) * f1IterP α (f1IterY α (f1NegMom f)) (y, p) := by
          intro α f
          have hfd_neg : ∀ (v : F1PhasePt) (g : F1PhasePt → ℂ) (w : F1PhasePt),
              fderiv ℂ (fun z => (-1 : ℂ) * g z) w v = (-1 : ℂ) * fderiv ℂ g w v := by
            intro v g w
            by_cases hd : DifferentiableAt ℂ g w
            · exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (hd.hasFDerivAt.const_mul (-1 : ℂ)).fderiv
            · have hnd : ¬ DifferentiableAt ℂ (fun z => (-1 : ℂ) * g z) w := fun h => hd <| by
                have h2 := h.const_mul (-1 : ℂ)
                have heq : (fun z => (-1 : ℂ) * ((-1 : ℂ) * g z)) = g := funext fun z => by ring
                rwa [heq] at h2
              rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]; simp
          have hiterP : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
              (f1DP i)^[n] (fun z => (-1 : ℂ) * g z) = fun w => (-1 : ℂ) * ((f1DP i)^[n] g) w := by
            intro i n
            induction n with
            | zero => intro g; rfl
            | succ n ih =>
              intro g; funext w
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g]
              exact hfd_neg (0, Pi.single i 1) _ w
          have hiterY : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
              (f1DY i)^[n] (fun z => (-1 : ℂ) * g z) = fun w => (-1 : ℂ) * ((f1DY i)^[n] g) w := by
            intro i n
            induction n with
            | zero => intro g; rfl
            | succ n ih =>
              intro g; funext w
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g]
              exact hfd_neg (Pi.single i 1, 0) _ w
          simp only [f1IterP, f1IterY]
          rw [show f1NegMom (fun z => (-1 : ℂ) * f z) = fun w => (-1 : ℂ) * f1NegMom f w from rfl,
            hiterY 0, hiterY 1, hiterY 2, hiterP 0, hiterP 1, hiterP 2]
        simp only [f1DropAdjoint, f1MultiSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        rw [show f1Piece (fun r y' p' => (-1 : ℂ) * f1ToDrop 1 (B_tot x.2 (x.1 - s)) r y' p') r =
          fun z => (-1 : ℂ) * f1Piece (f1ToDrop 1 (B_tot x.2 (x.1 - s))) r z from rfl, hlin]; ring
      simp only [f1ZAdjoint, f1OfDrop]
      split_ifs with hle
      · exact h1 (1 - d).toNat q.1 q.2
      · simp
    dsimp only [B_rev]
    rw [hsm, hsk d q ⟨hq.1, hq.2.trans_le hrtgt_f⟩]; rfl
  have hT6_rev := hF6.2.2.2.1 (ℂ × E_μ) D_s (Metric.ball (1 : ℂ) δ_a ×ˢ Ω') U_inv U_tgt
    H_rev Φ_rev Ψ_rev B_rev hRevFlow.1 hRevFlow.2 hBrev_fam hBrev_prin
  have hΦrev_at1 : ∀ μ ∈ Ω', ∀ q ∈ U_rev, Φ_rev 1 (1, μ) q = Φ1Inv μ q := fun μ hμ q hq => by
    simp only [Φ_rev, f4RevPhi, sub_self]
    have h0 := hFlow_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q ⟨hq.1, hq.2.trans_le hrrev_f⟩
    rw [h0]
    exact hΨ_tot_eq_Φ1Inv μ hμ q hq
  have hΦ1Inv_maps_w3_inv : ∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) U_w3 U_inv := fun μ hμ q hq => by
    rw [← hΨ_tot_eq_Φ1Inv μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]
    exact hΨ_maps_w3_inv μ hμ hq
  have hφ_tot_opInv_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap U_inv U_w3 (φ_tot_opInv μ) (Φ_rev 1 (1, μ)) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_inv →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_w3 →
        Set.MapsTo (Φ_rev 1 (1, μ)) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_opInv μ P) (f4NormalTransportZ (fun s => B_rev s (1, μ))
          (fun s => Φ_rev s (1, μ)) (fun s => Ψ_rev s (1, μ)) m P 1) := by
    intro μ hμ
    have hFlow_rev_μ : f4IsClassicalTubeFlow D_s (Set.univ : Set ℂ) U_inv ∅ U_tgt
        (fun s _ => H_rev s (1, μ)) (fun s _ => Φ_rev s (1, μ)) (fun s _ => Ψ_rev s (1, μ)) := by
      rcases hRevFlow.1 with ⟨h1, _, h3, h4, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
      refine ⟨h1, isOpen_univ, h3, h4, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
        fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, (1, μ), z.2.2))
          (h10 (p.1, (1, μ), p.2.2) ⟨hp.1, ⟨h1Ba, hμ⟩, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
        fun s hs _ _ => h11 s hs (1, μ) ⟨h1Ba, hμ⟩,
        fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, (1, μ), z.2.2))
          (h12 (p.1, (1, μ), p.2.2) ⟨hp.1, ⟨h1Ba, hμ⟩, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
        fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, (1, μ), z.2.2))
          (h13 (p.1, (1, μ), p.2.2) ⟨hp.1, ⟨h1Ba, hμ⟩, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
        fun _ _ _ _ _ h => h.elim,
        fun s hs _ _ z hz => h15 s hs (1, μ) ⟨h1Ba, hμ⟩ z hz,
        fun _ _ q hq => h16 (1, μ) ⟨h1Ba, hμ⟩ q hq,
        fun _ _ z hz => h17 (1, μ) ⟨h1Ba, hμ⟩ z hz,
        fun s hs _ _ q hq => h18 s hs (1, μ) ⟨h1Ba, hμ⟩ q hq,
        fun s hs _ _ z hz => h19 s hs (1, μ) ⟨h1Ba, hμ⟩ z hz,
        fun s hs _ _ q hq => h20 s hs (1, μ) ⟨h1Ba, hμ⟩ q hq⟩
    have hB_rev_μ : f4FamilyIsAnalytic 1 (D_s ×ˢ (Set.univ : Set ℂ)) U_tgt (fun x : ℂ × ℂ => B_rev x.1 (1, μ)) := by
      refine ⟨⟨hRevFlow.1.1.1.prod isOpen_univ, (h2_conicTube_basics 0 r_tgt).1, (h2_conicTube_basics 0 r_tgt).2.1,
        fun x hx => hBrev_fam.1.2.2.2.1 (x.1, (1, μ)) ⟨hx.1, h1Ba, hμ⟩,
        fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : (ℂ × ℂ) × F1PhasePt => ((z.1.1, (1, μ)), z.2))
            ((hBrev_fam.1.2.2.2.2 r).1 ((p.1.1, (1, μ)), p.2) ⟨⟨hp.1.1, h1Ba, hμ⟩, hp.2⟩)
            (h2_analyticAt_prod (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst) analyticAt_const) analyticAt_snd),
          fun x hx => (hBrev_fam.1.2.2.2.2 r).2 (x.1, (1, μ)) ⟨hx.1, h1Ba, hμ⟩⟩⟩,
        fun S K hS hSsub hK hKsub => ?_⟩
      obtain ⟨M, A, hM, hA0, hG⟩ := hBrev_fam.2 ((Prod.fst '' S) ×ˢ {(1, μ)}) K
        ((hS.image continuous_fst).prod isCompact_singleton)
        (by rintro ⟨s, y⟩ ⟨⟨x, hx, rfl⟩, rfl⟩; exact ⟨(hSsub hx).1, h1Ba, hμ⟩) hK hKsub
      exact ⟨M, A, hM, hA0, fun x hx => hG (x.1, (1, μ)) ⟨⟨x, hx, rfl⟩, rfl⟩⟩
    exact h4b2_h4TransportSheaf_spec hA hF6 h1Ds hFlow_rev_μ
      (fun s hs q hq hΦ => hRevFlow.2 s hs (1, μ) ⟨h1Ba, hμ⟩ q hq hΦ)
      ⟨(h2_conicTube_basics 0 r_w3).1, (h2_conicTube_basics 0 r_w3).2.1,
        fun _ hq => ⟨hq.1, hq.2.trans_le hrw3_tgt⟩,
        fun q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]; exact hΦ1Inv_maps_w3_inv μ hμ hq⟩
      hB_rev_μ (fun s hs q hq => hBrev_prin s hs (1, μ) ⟨h1Ba, hμ⟩ q hq)
      (fun s hs => hBrev_skew s hs (1, μ) ⟨h1Ba, hμ⟩)
  have hφ_right_inv : ∀ μ ∈ Ω', ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U_inv Q →
      f1ZEqOn U_w2 (φ_tot_op μ (φ_tot_opInv μ Q)) Q := by
    intro μ hμ m Q hQ
    have hF4 := (hF4Inv.1 E_μ D_t Ω' U_rev U_inv U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t)
      hFlow_inv hB_fam hB_prin).2.2
    have h1 := hF4 m 1 μ U_w3 U_w2 Q h1Dt hμ
      (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw3_rev⟩)
      (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw2_inv⟩)
      (hΨ_maps_w3_inv μ hμ) (hΦ_maps_w2_w3 μ hμ) hQ
    have hQrev_eq : f1ZEqOn U_w3 (φ_tot_opInv μ Q)
        (f4NormalTransportZ (fun s => f1ZSmul (-1) (B_tot μ (1 - s)))
          (f4RevPhi (fun τ => Φ_tot τ μ) (fun τ => Ψ_tot τ μ) 1)
          (f4RevPsi (fun τ => Φ_tot τ μ) (fun τ => Ψ_tot τ μ) 1) m Q 1) :=
      (hφ_tot_opInv_spec μ hμ).2 U_inv U_w3 m Q
        (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 Set.Subset.rfl
        (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 Set.Subset.rfl
        (fun q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]; exact hΦ1Inv_maps_w3_inv μ hμ hq) hQ
    have hQrev_ana : f1ZIsAnalytic m U_w3 (φ_tot_opInv μ Q) :=
      ((hφ_tot_opInv_spec μ hμ).1 U_inv U_w3
        (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 Set.Subset.rfl
        (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 Set.Subset.rfl
        (fun q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]; exact hΦ1Inv_maps_w3_inv μ hμ hq)).2.2.2.2.1 m Q hQ |>.1
    have h2 := (hφ_tot_spec μ hμ).2 U_w3 U_w2 m (φ_tot_opInv μ Q)
      (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
      (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw2_tgt⟩)
      (hΦ_maps_w2_w3 μ hμ) hQrev_ana
    intro d q hq
    have hΦ_cont_all : ∀ t ∈ D_t, ContinuousOn (Φ_tot t μ) U_big := fun t ht =>
      hFlow_all.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)) (fun z hz => ⟨ht, hμ, hz⟩)
    have hcongr := h4b2_f4NormalTransportZ_congr_at (W := U_w3) (D_src := U_src) (U_big := U_big) (B := B_tot μ) (m := m)
      hDt_star h1Dt
      (h2_conicTube_basics 0 r_w3).1 (fun _ h => ⟨h.1, h.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
      (hΦ_cont_all 1 h1Dt) (h2_conicTube_basics 0 r_f).1 ⟨hq.1, hq.2.trans_le hrw2_f⟩
      (hΦ_maps_w2_w3 μ hμ hq)
      (fun τ hτ => ⟨hΦ_cont_all τ hτ, fun z hz => hFlow_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ μ hμ z hz⟩)
      hQrev_eq d
    exact (h2 d q hq).trans ((hcongr).trans (h1 d q hq))
  have hRev_fam0 : ∀ Q : E_μ → F1ZSym, h2FamilyIsAnalytic 0 Ω' U_inv Q →
      h2FamilyIsAnalytic 0 Ω' U_w3 (fun μ => φ_tot_opInv μ (Q μ)) := by
    intro Q hQ
    have hQ_ext : f4FamilyIsAnalytic 0 (Metric.ball (1 : ℂ) δ_a ×ˢ Ω') U_inv (fun x : ℂ × E_μ => Q x.2) := by
      refine ⟨⟨Metric.isOpen_ball.prod hO', (h2_conicTube_basics 0 r_inv).1, (h2_conicTube_basics 0 r_inv).2.1,
        fun x hx d hd q hq => hQ.1.2.2.2.1 x.2 hx.2 d hd q hq,
        fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : (ℂ × E_μ) × F1PhasePt => (z.1.2, z.2))
            ((hQ.1.2.2.2.2 r).1 (p.1.2, p.2) ⟨hp.1.2, hp.2⟩)
            (h2_analyticAt_prod (analyticAt_snd.comp analyticAt_fst) analyticAt_snd),
          fun x hx q hq c hc => (hQ.1.2.2.2.2 r).2 x.2 hx.2 q hq c hc⟩⟩,
        fun S K hS hSsub hK hKsub => ?_⟩
      obtain ⟨M, A, hM, hA0, hG⟩ := hQ.2 (Prod.snd '' S) K (hS.image continuous_snd)
        (by rintro _ ⟨x, hx, rfl⟩; exact (hSsub hx).2) hK hKsub
      exact ⟨M, A, hM, hA0, fun x hx => hG x.2 ⟨x, hx, rfl⟩⟩
    have hQ_fam := hT6_rev.1 E_μ 0 Ω' (fun _ => 1) (fun μ => ((1 : ℂ), μ)) U_w3 (fun x => Q x.2) hO'
      analyticOnNhd_const (fun _ _ => h2_analyticAt_prod analyticAt_const analyticAt_id) (fun μ hμ => ⟨h1Ds, h1Ba, hμ⟩)
      (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw3_tgt⟩)
      (fun μ hμ q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]; exact hΦ1Inv_maps_w3_inv μ hμ hq)
      hQ_ext
    have hEq : ∀ μ ∈ Ω', f1ZEqOn U_w3 (φ_tot_opInv μ (Q μ))
        (f4NormalTransportZ (fun s => B_rev s (1, μ)) (fun s => Φ_rev s (1, μ)) (fun s => Ψ_rev s (1, μ)) 0 (Q μ) 1) :=
      fun μ hμ => (hφ_tot_opInv_spec μ hμ).2 U_inv U_w3 0 (Q μ)
        (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 Set.Subset.rfl
        (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 Set.Subset.rfl
        (fun q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]; exact hΦ1Inv_maps_w3_inv μ hμ hq)
        (h4b2b_f1ZIsAnalytic_of_family hQ_ext (μ := ((1 : ℂ), μ)) ⟨h1Ba, hμ⟩)
    refine ⟨⟨hO', (h2_conicTube_basics 0 r_w3).1, (h2_conicTube_basics 0 r_w3).2.1,
      fun μ hμ d hd q hq => by dsimp only; rw [hEq μ hμ d q hq]; exact hQ_fam.1.2.2.2.1 μ hμ d hd q hq,
      fun r => ⟨fun x hx => ((hQ_fam.1.2.2.2.2 r).1 x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ω' ×ˢ U_w3, (hO'.prod (h2_conicTube_basics 0 r_w3).1).mem_nhds hx, fun z hz => (hEq z.1 hz.1 _ z.2 hz.2).symm⟩),
        fun μ hμ q hq c hc => by
          simp only [f1ZPiece]
          rw [hEq μ hμ _ (q.1, c • q.2) ((h2_conicTube_basics 0 r_w3).2.1 q hq c hc), hEq μ hμ _ q hq]
          exact (hQ_fam.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
      fun S K hS hSs hK hKs => by
        obtain ⟨M, A, hM, hA0, hG⟩ := hQ_fam.2 S K hS hSs hK hKs
        exact ⟨M, A, hM, hA0, fun μ hμ => ⟨hM, hA0, fun r q hq => by
          change ‖φ_tot_opInv μ (Q μ) (0 - r) q.1 q.2‖ ≤ _
          rw [hEq μ (hSs hμ) _ q (hKs hq)]; exact (hG μ hμ).2.2 r q hq⟩⟩⟩
  exact ⟨hΦrev_at1, hΦ1Inv_maps_w3_inv, hφ_tot_opInv_spec, hφ_right_inv, hRev_fam0⟩

/-- Step 9 helper for `h4b2b_normalized_generator`: inner-unit comparison `Θ_1 = φ_tot_opInv ∘ ψ1`
via `T_f_8`, construction of `W_1` and `U_u`, and forward/backward commutation laws on `U_w2`/`U_v3`. -/
private lemma h4b2b_normgen_step9_inner
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω' Ω_1 : Set E_μ} {r0 r_f r_src r_tgt r_rev r_inv r_w3 r_w2 r_v3 : ℝ}
    {Φ1 Φ1Inv : E_μ → F1PhasePt → F1PhasePt}
    {ψ1 ψ1Inv : E_μ → F1ZSym → F1ZSym}
    {H_tot : ℂ → E_μ → F1PhasePt → ℂ}
    {Φ_tot Ψ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt}
    {B_tot : E_μ → ℂ → F1ZSym}
    {Φ_rev : ℂ → (ℂ × E_μ) → F1PhasePt → F1PhasePt}
    {φ_tot_op φ_tot_opInv : E_μ → F1ZSym → F1ZSym}
    (hO' : IsOpen Ω') (hΩ'1_top : Ω' ⊆ Ω_1)
    (hrf_le_0 : r_f ≤ r0) (hrtgt_src : r_tgt ≤ r_src) (hrrev_tgt : r_rev ≤ r_tgt)
    (hrrev_f : r_rev ≤ r_f) (hrinv_f : r_inv ≤ r_f) (hrw3_rev : r_w3 ≤ r_rev)
    (hrw3_tgt : r_w3 ≤ r_tgt) (hrw3_f : r_w3 ≤ r_f) (hrw2_inv : r_w2 ≤ r_inv)
    (hrw2_tgt : r_w2 ≤ r_tgt) (hrw2_f : r_w2 ≤ r_f) (hrv3_w3 : r_v3 ≤ r_w3) (hrv3_f : r_v3 ≤ r_f)
    (hΦ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hΦ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hPhase_inv : ∀ μ ∈ Ω_1, ∀ pt ∈ h2ConicTube 0 r0,
      (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
      (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt))
    (hPhase_hom : ∀ μ ∈ Ω_1, ∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
      Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
      Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2))
    (hψ1_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1 μ) (Φ1 μ))
    (hψ1Inv_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1Inv μ) (Φ1Inv μ))
    (hψ1_inv : ∀ μ ∈ Ω_1, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h2ConicTube 0 r0 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h2ConicTube 0 r0 →
      Set.MapsTo (Φ1 μ) V2 V1 → Set.MapsTo (Φ1Inv μ) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψ1Inv μ (ψ1 μ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ1 μ (ψ1Inv μ Q)) Q))
    (hψ1_coord : ∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_1 (h2ConicTube 0 r0) (fun μ => ψ1 μ (f1ZCoordY i)))
    (hFlow_all : f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) (3 / 2)) Ω' (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (h2ConicTube 0 r_f) H_tot Φ_tot Ψ_tot)
    (hB_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) (3 / 2) ×ˢ Ω') (h2ConicTube 0 r_f) (fun p : ℂ × E_μ => B_tot p.2 p.1))
    (hB_prin : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_f, f1Principal 1 (B_tot μ t) q = H_tot t μ q)
    (hLeftInv_tot : ∀ μ ∈ Ω', ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ q ∈ h2ConicTube 0 r_f,
      Φ_tot t μ q ∈ h2ConicTube 0 r_src → Ψ_tot t μ (Φ_tot t μ q) = q)
    (hΦ_tot_maps_w2_w3 : ∀ μ ∈ Ω', Set.MapsTo (Φ_tot 1 μ) (h2ConicTube 0 r_w2) (h2ConicTube 0 r_w3))
    (hΦ1_maps_w2_w3 : ∀ μ ∈ Ω', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_w2) (h2ConicTube 0 r_w3))
    (hΦ1_maps_inv_rev : ∀ μ ∈ Ω', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_inv) (h2ConicTube 0 r_rev))
    (hΦ1Inv_maps_w3_inv : ∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) (h2ConicTube 0 r_w3) (h2ConicTube 0 r_inv))
    (hΦ1Inv_maps_v3_w2 : ∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) (h2ConicTube 0 r_v3) (h2ConicTube 0 r_w2))
    (hΦrev_at1 : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_rev, Φ_rev 1 (1, μ) q = Φ1Inv μ q)
    (hφ_tot_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_src) (h2ConicTube 0 r_tgt) (φ_tot_op μ) (Φ_tot 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ h2ConicTube 0 r_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h2ConicTube 0 r_tgt →
        Set.MapsTo (Φ_tot 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_op μ P) (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m P 1))
    (hφ_tot_opInv_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap (h2ConicTube 0 r_inv) (h2ConicTube 0 r_w3) (φ_tot_opInv μ) (Φ_rev 1 (1, μ)))
    (hφ_right_inv : ∀ μ ∈ Ω', ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (h2ConicTube 0 r_inv) Q →
      f1ZEqOn (h2ConicTube 0 r_w2) (φ_tot_op μ (φ_tot_opInv μ Q)) Q)
    (hRev_fam0 : ∀ Q : E_μ → F1ZSym, h2FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_inv) Q →
      h2FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_w3) (fun μ => φ_tot_opInv μ (Q μ))) :
    let U_w3 := h2ConicTube 0 r_w3
    let U_w2 := h2ConicTube 0 r_w2
    let U_v3 := h2ConicTube 0 r_v3
    let Θ_1 : E_μ → F1ZSym → F1ZSym := fun μ Q => φ_tot_opInv μ (ψ1 μ Q)
    let W_1 : E_μ → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff Θ_1 μ)
    let U_u : E_μ → F1ZSym := fun μ => φ_tot_op μ (W_1 μ)
    (∀ μ ∈ Ω', ∀ V : Set F1PhasePt, V ⊆ U_w3 → IsOpen V → f1IsConic V → f1IsLocalOpMap V V (Θ_1 μ) id) ∧
    (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω' U_w3 (fun μ => f4CoordDiff Θ_1 μ i)) ∧
    h2FamilyIsAnalytic 0 Ω' U_w3 W_1 ∧
    (∀ μ ∈ Ω', f1ZIsAnalytic 0 U_w3 (f1ZAdjoint 0 (W_1 μ))) ∧
    (∀ μ ∈ Ω', ∀ q ∈ U_w3, f1Principal 0 (f1ZAdjoint 0 (W_1 μ)) q = 1) ∧
    h2FamilyIsAnalytic 0 Ω' U_w2 U_u ∧
    h2FamilyIsAnalytic 0 Ω' U_w2 (fun μ => φ_tot_op μ (f1ZAdjoint 0 (W_1 μ))) ∧
    (∀ μ ∈ Ω', f1ZEqOn U_w2 (f1ZAdjoint 0 (U_u μ)) (φ_tot_op μ (f1ZAdjoint 0 (W_1 μ)))) ∧
    (∀ μ ∈ Ω', ∀ q ∈ U_w2, f1Principal 0 (U_u μ) q = 1) ∧
    (∀ μ ∈ Ω', f1IsLocalOpMap U_w3 U_w2 (φ_tot_op μ) (fun f q => f (Φ_tot 1 μ q))) ∧
    (∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      f1ZEqOn U_w2 (f1ZProd 0 1 (U_u μ) (φ_tot_op μ P)) (f1ZProd 1 0 (ψ1 μ P) (U_u μ))) ∧
    (∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      f1ZEqOn U_v3 (f1ZProd 0 1 (f1ZAdjoint 0 (W_1 μ)) (φ_tot_opInv μ P))
        (f1ZProd 1 0 (ψ1Inv μ P) (f1ZAdjoint 0 (W_1 μ)))) ∧
    h2FamilyIsAnalytic 0 Ω' U_w3 (fun μ => f1ZAdjoint 0 (W_1 μ)) := by
  intro U_w3 U_w2 U_v3 Θ_1 W_1 U_u
  let D_t : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  let U_src := h2ConicTube 0 r_src
  let U_big := h2ConicTube 0 r_f
  let U_rev := h2ConicTube 0 r_rev
  let U_inv := h2ConicTube 0 r_inv
  have h1Dt : (1 : ℂ) ∈ D_t := by simp only [D_t, Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have hΘ1_auto : ∀ μ ∈ Ω', ∀ V : Set F1PhasePt, V ⊆ U_w3 → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (Θ_1 μ) id := by
    intro μ hμ V hVs hVo hVc
    have hψ1_sh' : f1IsSheafLocalOpMap U_rev U_inv (ψ1 μ) (Φ1 μ) := fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
      hψ1_sh μ (hΩ'1_top hμ) V1 V2 h1o h1c (h1s.trans fun _ h => ⟨h.1, h.2.trans_le (hrrev_f.trans hrf_le_0)⟩)
        h2o h2c (h2s.trans fun _ h => ⟨h.1, h.2.trans_le (hrinv_f.trans hrf_le_0)⟩) hM
    have hφI_sh : f1IsSheafLocalOpMap U_inv U_w3 (φ_tot_opInv μ) (Φ1Inv μ) := fun V1 V2 h1o h1c h1s h2o h2c h2s hM => by
      have hM' : Set.MapsTo (Φ_rev 1 (1, μ)) V2 V1 := fun q hq => by
        rw [hΦrev_at1 μ hμ q ⟨(h2s hq).1, (h2s hq).2.trans_le hrw3_rev⟩]; exact hM hq
      have hL := hφ_tot_opInv_spec μ hμ V1 V2 h1o h1c h1s h2o h2c h2s hM'
      exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
        fun q hq => by simpa [hΦrev_at1 μ hμ q ⟨(h2s hq).1, (h2s hq).2.trans_le hrw3_rev⟩] using (hL.2.2.2.2.1 m P hP).2 q hq⟩,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
    have hΦ1_cont : ContinuousOn (Φ1 μ) U_inv :=
      hΦ1_ana.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun q hq => ⟨hΩ'1_top hμ, hq.1, hq.2.trans_le (hrinv_f.trans hrf_le_0)⟩)
    have hComp := h4b2c_sheafLocal_comp hA (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1
      hΦ1_cont (fun q hq c hc => (hPhase_hom μ (hΩ'1_top hμ) q ⟨hq.1, hq.2.trans_le (hrinv_f.trans hrf_le_0)⟩ c hc).1)
      (hΦ1Inv_maps_w3_inv μ hμ) hψ1_sh' hφI_sh
    have hId : ∀ q ∈ U_w3, Φ1 μ (Φ1Inv μ q) = q := fun q hq =>
      (hPhase_inv μ (hΩ'1_top hμ) q ⟨hq.1, hq.2.trans_le (hrw3_f.trans hrf_le_0)⟩).2
        ⟨(hΦ1Inv_maps_w3_inv μ hμ hq).1, (hΦ1Inv_maps_w3_inv μ hμ hq).2.trans_le (hrinv_f.trans hrf_le_0)⟩
    have hL := hComp V V hVo hVc (hVs.trans fun _ h => ⟨h.1, h.2.trans_le hrw3_rev⟩) hVo hVc hVs
      (fun q hq => by dsimp only; rw [hId q (hVs hq)]; exact hq)
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by simpa [hId q (hVs hq)] using (hL.2.2.2.2.1 m P hP).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hΘ1_diff : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω' U_w3 (fun μ => f4CoordDiff Θ_1 μ i) := by
    intro i
    have hψYi_inv : h2FamilyIsAnalytic 0 Ω' U_inv (fun μ => ψ1 μ (f1ZCoordY i)) := by
      have hC := hψ1_coord i
      refine ⟨⟨hO', (h2_conicTube_basics 0 r_inv).1, (h2_conicTube_basics 0 r_inv).2.1,
        fun μ hμ d hd q hq => hC.1.2.2.2.1 μ (hΩ'1_top hμ) d hd q ⟨hq.1, hq.2.trans_le (hrinv_f.trans hrf_le_0)⟩,
        fun r => ⟨fun p hp => (hC.1.2.2.2.2 r).1 p ⟨hΩ'1_top hp.1, hp.2.1, hp.2.2.trans_le (hrinv_f.trans hrf_le_0)⟩,
          fun μ hμ q hq c hc => (hC.1.2.2.2.2 r).2 μ (hΩ'1_top hμ) q ⟨hq.1, hq.2.trans_le (hrinv_f.trans hrf_le_0)⟩ c hc⟩⟩,
        fun S K hS hSsub hK hKsub =>
          hC.2 S K hS (hSsub.trans hΩ'1_top) hK (hKsub.trans fun _ h => ⟨h.1, h.2.trans_le (hrinv_f.trans hrf_le_0)⟩)⟩
    have hΘ_fam : h2FamilyIsAnalytic 0 Ω' U_w3 (fun μ => Θ_1 μ (f1ZCoordY i)) := hRev_fam0 _ hψYi_inv
    have hYi_w3 := h4b2c_f1ZIsAnalytic_coordY hA (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 i
    refine ⟨⟨hO', (h2_conicTube_basics 0 r_w3).1, (h2_conicTube_basics 0 r_w3).2.1,
      fun μ hμ d hd q hq => by simp [f4CoordDiff, f1ZSub, hΘ_fam.1.2.2.2.1 μ hμ d hd q hq, hYi_w3.1 d hd q hq],
      fun r => ⟨fun x hx => ((hΘ_fam.1.2.2.2.2 r).1 x hx).sub ((hYi_w3.2.2.2.1 r).1 x.2 hx.2 |>.comp analyticAt_snd),
        fun μ hμ q hq c hc => by
          have h1 := (hΘ_fam.1.2.2.2.2 r).2 μ hμ q hq c hc
          have h2 := (hYi_w3.2.2.2.1 r).2 q hq c hc
          simp only [f1ZPiece, f1Piece, f1ToDrop] at h1 h2
          change Θ_1 μ (f1ZCoordY i) (0 - r) q.1 (c • q.2) - f1ZCoordY i (0 - r) q.1 (c • q.2) =
            c ^ ((0 : ℤ) - r) * (Θ_1 μ (f1ZCoordY i) (0 - r) q.1 q.2 - f1ZCoordY i (0 - r) q.1 q.2)
          rw [h1, h2]; ring⟩⟩,
      fun S K hS hSs hK hKs => by
        obtain ⟨M1, A1, hM1, hA1, hG1'⟩ := hΘ_fam.2 S K hS hSs hK hKs
        obtain ⟨M2, A2, hM2, hA2, hG2'⟩ := hYi_w3.2.2.2.2 K hK hKs
        refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun μ hμ =>
          ⟨by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩⟩
        have h1 := (hG1' μ hμ).2.2 r q hq
        have h2 := hG2' r q hq
        have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
        have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
        calc ‖f1ToDrop 0 (f4CoordDiff Θ_1 μ i) r q.1 q.2‖
            ≤ ‖f1ToDrop 0 (Θ_1 μ (f1ZCoordY i)) r q.1 q.2‖ + ‖f1ToDrop 0 (f1ZCoordY i) r q.1 q.2‖ := norm_sub_le _ _
          _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
          _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
          _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩
  have hF8_res := hF8.2.2.2.2.2.2 E_μ Ω' U_w3 Θ_1 hO'
    (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => h.1) hΘ1_auto hΘ1_diff
  have hφ_tot_fam_w2 : ∀ (m : ℤ) (F : E_μ → F1ZSym), h2FamilyIsAnalytic m Ω' U_w3 F →
      h2FamilyIsAnalytic m Ω' U_w2 (fun μ => φ_tot_op μ (F μ)) := by
    intro m F hF
    have hQ_src_flow : f4IsClassicalTubeFlow D_t Ω' U_w3 ∅ U_big H_tot Φ_tot Ψ_tot := by
      rcases hFlow_all with ⟨h1, h2, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
      exact ⟨h1, h2, (h2_conicTube_basics 0 r_w3).1, (h2_conicTube_basics 0 r_w3).2.1, isOpen_empty, fun _ h => h.elim,
        h7, h8, Set.empty_subset _, h10, h11, h12,
        h13.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩,
        fun _ _ _ _ _ h => h.elim,
        fun t ht ν hν z hz => h15 t ht ν hν z ⟨hz.1, hz.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩, h16,
        fun ν hν z hz => h17 ν hν z ⟨hz.1, hz.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩, h18,
        fun t ht ν hν z hz => h19 t ht ν hν z ⟨hz.1, hz.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩, h20⟩
    have hT6_w3 := hF6.2.2.2.1 E_μ D_t Ω' U_w3 U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t)
      hQ_src_flow (fun t ht ν hν q hq hΦ => hLeftInv_tot ν hν t ht q hq ⟨hΦ.1, hΦ.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
      hB_fam hB_prin
    have hQ_fam := hT6_w3.1 E_μ m Ω' (fun _ => 1) id U_w2 F hO' analyticOnNhd_const analyticOnNhd_id
      (fun μ hμ => ⟨h1Dt, hμ⟩) (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1
      (fun _ h => ⟨h.1, h.2.trans_le hrw2_f⟩) hΦ_tot_maps_w2_w3 hF
    have hEq : ∀ μ ∈ Ω', f1ZEqOn U_w2 (φ_tot_op μ (F μ))
        (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m (F μ) 1) := fun μ hμ =>
      (hφ_tot_spec μ hμ).2 U_w3 U_w2 m (F μ)
        (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
        (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw2_tgt⟩)
        (hΦ_tot_maps_w2_w3 μ hμ) (h4b2b_f1ZIsAnalytic_of_family hF hμ)
    refine ⟨⟨hO', (h2_conicTube_basics 0 r_w2).1, (h2_conicTube_basics 0 r_w2).2.1,
      fun μ hμ d hd q hq => by dsimp only; rw [hEq μ hμ d q hq]; exact hQ_fam.1.2.2.2.1 μ hμ d hd q hq,
      fun r => ⟨fun x hx => ((hQ_fam.1.2.2.2.2 r).1 x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ω' ×ˢ U_w2, (hO'.prod (h2_conicTube_basics 0 r_w2).1).mem_nhds hx, fun z hz => (hEq z.1 hz.1 _ z.2 hz.2).symm⟩),
        fun μ hμ q hq c hc => by
          simp only [f1ZPiece]
          rw [hEq μ hμ _ (q.1, c • q.2) ((h2_conicTube_basics 0 r_w2).2.1 q hq c hc), hEq μ hμ _ q hq]
          exact (hQ_fam.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
      fun S K hS hSs hK hKs => by
        obtain ⟨M, A, hM, hA0, hG⟩ := hQ_fam.2 S K hS hSs hK hKs
        exact ⟨M, A, hM, hA0, fun μ hμ => ⟨hM, hA0, fun r q hq => by
          change ‖φ_tot_op μ (F μ) (m - r) q.1 q.2‖ ≤ _
          rw [hEq μ (hSs hμ) _ q (hKs hq)]; exact (hG μ hμ).2.2 r q hq⟩⟩⟩
  have hUu_fam : h2FamilyIsAnalytic 0 Ω' U_w2 U_u := hφ_tot_fam_w2 0 W_1 hF8_res.1
  have hUuAdj_fam : h2FamilyIsAnalytic 0 Ω' U_w2 (fun μ => φ_tot_op μ (f1ZAdjoint 0 (W_1 μ))) :=
    hφ_tot_fam_w2 0 (fun μ => f1ZAdjoint 0 (W_1 μ)) hF8_res.2.1
  have hφ_loc_w2 : ∀ μ ∈ Ω', f1IsLocalOpMap U_w3 U_w2 (φ_tot_op μ) (fun f q => f (Φ_tot 1 μ q)) := fun μ hμ =>
    (hφ_tot_spec μ hμ).1 U_w3 U_w2
      (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩)
      (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw2_tgt⟩)
      (hΦ_tot_maps_w2_w3 μ hμ)
  have hUu_ana : ∀ μ ∈ Ω', f1ZIsAnalytic 0 U_w2 (U_u μ) := fun μ hμ => h4b2b_f1ZIsAnalytic_of_family hUu_fam hμ
  have hUu_adj_eq : ∀ μ ∈ Ω', f1ZEqOn U_w2 (f1ZAdjoint 0 (U_u μ)) (φ_tot_op μ (f1ZAdjoint 0 (W_1 μ))) := fun μ hμ d q hq =>
    ((hφ_loc_w2 μ hμ).2.2.2.2.2.2 0 (W_1 μ) (h4b2b_f1ZIsAnalytic_of_family hF8_res.1 hμ) d q hq).symm
  have hUu_prin : ∀ μ ∈ Ω', ∀ q ∈ U_w2, f1Principal 0 (U_u μ) q = 1 := fun μ hμ q hq => by
    have h1 := ((hφ_loc_w2 μ hμ).2.2.2.2.1 0 (W_1 μ) (h4b2b_f1ZIsAnalytic_of_family hF8_res.1 hμ)).2 q hq
    rw [h1]
    exact (hF8_res.2.2.1 μ hμ).1.2 _ (hΦ_tot_maps_w2_w3 μ hμ hq)
  have hW1_adj_ana : ∀ μ ∈ Ω', f1ZIsAnalytic 0 U_w3 (f1ZAdjoint 0 (W_1 μ)) := fun μ hμ =>
    h4b2b_f1ZIsAnalytic_of_family hF8_res.2.1 hμ
  have hW1_adj_prin : ∀ μ ∈ Ω', ∀ q ∈ U_w3, f1Principal 0 (f1ZAdjoint 0 (W_1 μ)) q = 1 := fun μ hμ q hq => by
    have h2 : f1Principal 0 (f1ZAdjoint 0 (W_1 μ)) q = f1Principal 0 (W_1 μ) (q.1, -q.2) := by
      simp [f1Principal, f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]
    rw [h2]
    exact (hF8_res.2.2.1 μ hμ).1.2 _ (by simpa [neg_one_smul] using (h2_conicTube_basics 0 r_w3).2.1 q hq (-1) (by norm_num))
  have hψ1_ad_eq : ∀ μ ∈ Ω', ∀ (m : ℤ) (A : F1ZSym), f1ZIsAnalytic m U_src A →
      f1ZEqOn U_w2 (ψ1 μ A) (f1ZProd m 0 (f1ZProd 0 m (U_u μ) (φ_tot_op μ A)) (f1ZAdjoint 0 (U_u μ))) := by
    intro μ hμ m A hA_src
    have hA_w3 : f1ZIsAnalytic m U_w3 A :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_src) (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le (hrw3_tgt.trans hrtgt_src)⟩) hA_src
    have hA_rev : f1ZIsAnalytic m U_rev A :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_src) (h2_conicTube_basics 0 r_rev).1 (h2_conicTube_basics 0 r_rev).2.1
        (fun _ h => ⟨h.1, h.2.trans_le (hrrev_tgt.trans hrtgt_src)⟩) hA_src
    have hψ1A_inv : f1ZIsAnalytic m U_inv (ψ1 μ A) :=
      ((hψ1_sh μ (hΩ'1_top hμ) U_rev U_inv
        (h2_conicTube_basics 0 r_rev).1 (h2_conicTube_basics 0 r_rev).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrrev_f.trans hrf_le_0)⟩)
        (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrinv_f.trans hrf_le_0)⟩)
        (hΦ1_maps_inv_rev μ hμ)).2.2.2.2.1 m A hA_rev).1
    have hΘA := (hF8_res.2.2.1 μ hμ).2.2.2.2.1 m A hA_w3
    have hW1_a := h4b2b_f1ZIsAnalytic_of_family hF8_res.1 hμ
    have hW1adj_a := hW1_adj_ana μ hμ
    have hloc := hφ_loc_w2 μ hμ
    intro d q hq
    have h1 := (hφ_right_inv μ hμ m (ψ1 μ A) hψ1A_inv d q hq).symm
    have h2 := hloc.1 _ _ hΘA d q hq
    have h3 := hloc.2.2.2.2.2.1 m 0 (f1ZProd 0 m (W_1 μ) A) (f1ZAdjoint 0 (W_1 μ))
      (by simpa only [zero_add] using h4b2c_f1ZIsAnalytic_prod hA hW1_a hA_w3) hW1adj_a d q hq
    have h4 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_w2).1 m 0
      (hloc.2.2.2.2.2.1 0 m (W_1 μ) A hW1_a hA_w3)
      (fun deg w hw => (hUu_adj_eq μ hμ deg w hw).symm) d q hq
    exact h1.trans (h2.trans (h3.trans h4))
  have hAssoc_gen : ∀ (U : Set F1PhasePt) (m1 m2 m3 : ℤ) (A B C : F1ZSym),
      f1ZIsAnalytic m1 U A → f1ZIsAnalytic m2 U B → f1ZIsAnalytic m3 U C →
      f1ZEqOn U (f1ZProd (m1 + m2) m3 (f1ZProd m1 m2 A B) C)
        (f1ZProd m1 (m2 + m3) A (f1ZProd m2 m3 B C)) := fun U m1 m2 m3 A B C hA1 hB1 hC1 d q hq => by
    have ha := (hF1.1 U m1 m2 m3 (f1ToDrop m1 A) (f1ToDrop m2 B) (f1ToDrop m3 C) hA1.2 hB1.2 hC1.2).2.2.1
    simp only [f1ZProd, f1OfDrop, add_assoc]
    split_ifs with hle
    · simpa only [h4b2_f1ToDrop_ofDrop] using ha (m1 + (m2 + m3) - d).toNat q hq
    · rfl
  have hψ1_comm_w2 : ∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      f1ZEqOn U_w2 (f1ZProd 0 1 (U_u μ) (φ_tot_op μ P)) (f1ZProd 1 0 (ψ1 μ P) (U_u μ)) := by
    intro μ hμ P hP_all
    have hP_src := h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_src).1 (h2_conicTube_basics 0 r_src).2.1 (fun _ h => h.1) hP_all
    have hP_w3 := h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => h.1) hP_all
    have hφP_w2 : f1ZIsAnalytic 1 U_w2 (φ_tot_op μ P) := ((hφ_loc_w2 μ hμ).2.2.2.2.1 1 P hP_w3).1
    have hUadj_w2 : f1ZIsAnalytic 0 U_w2 (f1ZAdjoint 0 (U_u μ)) := h4b2c_f1ZIsAnalytic_adjoint hA (hUu_ana μ hμ)
    have hUnitL : f1ZEqOn U_w2 (f1ZProd 0 0 (f1ZAdjoint 0 (U_u μ)) (U_u μ)) f1ZOne := by
      intro d q hq
      have h1 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_w2).1 0 0 (Q1 := U_u μ) (Q2 := U_u μ) (hUu_adj_eq μ hμ) (fun _ _ _ => rfl) d q hq
      have h2 := ((hφ_loc_w2 μ hμ).2.2.2.2.2.1 0 0 (f1ZAdjoint 0 (W_1 μ)) (W_1 μ) (hW1_adj_ana μ hμ)
        (h4b2b_f1ZIsAnalytic_of_family hF8_res.1 hμ) d q hq).symm
      have h3 := (hφ_loc_w2 μ hμ).1 _ _ (hF8_res.2.2.1 μ hμ).2.1 d q hq
      have h4 := (hφ_loc_w2 μ hμ).2.1 d q hq
      exact h1.trans (h2.trans (h3.trans h4))
    intro d q hq
    have h1 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_w2).1 1 0 (Q1 := U_u μ) (Q2 := U_u μ) (hψ1_ad_eq μ hμ 1 P hP_src) (fun _ _ _ => rfl) d q hq
    have h2 := hAssoc_gen U_w2 1 0 0 (f1ZProd 0 1 (U_u μ) (φ_tot_op μ P)) (f1ZAdjoint 0 (U_u μ)) (U_u μ)
      (by simpa only [zero_add] using h4b2c_f1ZIsAnalytic_prod hA (hUu_ana μ hμ) hφP_w2) hUadj_w2 (hUu_ana μ hμ) d q hq
    have h3 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_w2).1 1 0
      (P1 := f1ZProd 0 1 (U_u μ) (φ_tot_op μ P)) (P2 := f1ZProd 0 1 (U_u μ) (φ_tot_op μ P)) (fun _ _ _ => rfl) hUnitL d q hq
    have h4 := h4b2c_f1ZProd_one_right hA 1
      (by simpa only [zero_add] using (h4b2c_f1ZIsAnalytic_prod hA (hUu_ana μ hμ) hφP_w2).1) d q hq
    exact (h1.trans (h2.trans (h3.trans h4))).symm
  have hψ1Inv_comm_v3 : ∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      f1ZEqOn U_v3 (f1ZProd 0 1 (f1ZAdjoint 0 (W_1 μ)) (φ_tot_opInv μ P))
        (f1ZProd 1 0 (ψ1Inv μ P) (f1ZAdjoint 0 (W_1 μ))) := by
    intro μ hμ P hP_all
    have hP_w2 := h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => h.1) hP_all
    set V1_m : Set F1PhasePt := U_w3 ∩ Φ1Inv μ ⁻¹' U_w2
    have hΦ1Inv_cont : ContinuousOn (Φ1Inv μ) U_w3 :=
      hΦ1Inv_ana.continuousOn.comp ((continuousOn_const (c := μ)).prodMk continuousOn_id)
        (fun q hq => ⟨hΩ'1_top hμ, hq.1, hq.2.trans_le (hrw3_f.trans hrf_le_0)⟩)
    have hV1m_o : IsOpen V1_m := hΦ1Inv_cont.isOpen_inter_preimage (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w2).1
    have hV1m_c : f1IsConic V1_m := fun q hq c hc =>
      ⟨(h2_conicTube_basics 0 r_w3).2.1 q hq.1 c hc, by
        change Φ1Inv μ (q.1, c • q.2) ∈ U_w2
        rw [(hPhase_hom μ (hΩ'1_top hμ) q ⟨hq.1.1, hq.1.2.trans_le (hrw3_f.trans hrf_le_0)⟩ c hc).2]
        exact (h2_conicTube_basics 0 r_w2).2.1 _ hq.2 c hc⟩
    have hMaps_21 : Set.MapsTo (Φ1 μ) U_w2 V1_m := fun q hq =>
      ⟨hΦ1_maps_w2_w3 μ hμ hq, by
        change Φ1Inv μ (Φ1 μ q) ∈ U_w2
        rw [(hPhase_inv μ (hΩ'1_top hμ) q ⟨hq.1, hq.2.trans_le (hrw2_f.trans hrf_le_0)⟩).1
          ⟨(hΦ1_maps_w2_w3 μ hμ hq).1, (hΦ1_maps_w2_w3 μ hμ hq).2.trans_le (hrw3_f.trans hrf_le_0)⟩]; exact hq⟩
    have hCancel := (hψ1_inv μ (hΩ'1_top hμ) V1_m U_w2 hV1m_o hV1m_c
      (Set.inter_subset_left.trans fun _ h => ⟨h.1, h.2.trans_le (hrw3_f.trans hrf_le_0)⟩)
      (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1
      (fun _ h => ⟨h.1, h.2.trans_le (hrw2_f.trans hrf_le_0)⟩) hMaps_21 (fun _ h => h.2)).2 1 P hP_w2
    have hψ1InvP_v3 : f1ZIsAnalytic 1 U_v3 (ψ1Inv μ P) :=
      ((hψ1Inv_sh μ (hΩ'1_top hμ) U_w2 U_v3
        (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw2_f.trans hrf_le_0)⟩)
        (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrv3_f.trans hrf_le_0)⟩)
        (hΦ1Inv_maps_v3_w2 μ hμ)).2.2.2.2.1 1 P hP_w2).1
    have hφInv_v3_loc := hφ_tot_opInv_spec μ hμ U_w2 U_v3
      (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrw2_inv⟩)
      (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1 (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩)
      (fun q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le (hrv3_w3.trans hrw3_rev)⟩]; exact hΦ1Inv_maps_v3_w2 μ hμ hq)
    have hΘ_v3 := (hF8.2.2.2.2.2.2 E_μ Ω' U_v3 Θ_1 hO'
      (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1 (fun _ h => h.1)
      (fun ν hν V hVs hVo hVc => hΘ1_auto ν hν V (hVs.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩) hVo hVc)
      (fun i => ⟨⟨hO', (h2_conicTube_basics 0 r_v3).1, (h2_conicTube_basics 0 r_v3).2.1,
          fun ν hν d hd q hq => (hΘ1_diff i).1.2.2.2.1 ν hν d hd q ⟨hq.1, hq.2.trans_le hrv3_w3⟩,
          fun r => ⟨fun x hx => ((hΘ1_diff i).1.2.2.2.2 r).1 x ⟨hx.1, hx.2.1, hx.2.2.trans_le hrv3_w3⟩,
            fun ν hν q hq c hc => ((hΘ1_diff i).1.2.2.2.2 r).2 ν hν q ⟨hq.1, hq.2.trans_le hrv3_w3⟩ c hc⟩⟩,
        fun S K hS hSs hK hKs => (hΘ1_diff i).2 S K hS hSs hK (hKs.trans fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩)⟩)).2.2.1 μ hμ
    have hAd_v3 : f1ZEqOn U_v3 (φ_tot_opInv μ P)
        (f1ZProd 1 0 (f1ZProd 0 1 (W_1 μ) (ψ1Inv μ P)) (f1ZAdjoint 0 (W_1 μ))) := fun d q hq =>
      (hφInv_v3_loc.1 _ _ (fun deg w hw => (hCancel deg w hw).symm) d q hq).trans (hΘ_v3.2.2.2.2.1 1 (ψ1Inv μ P) hψ1InvP_v3 d q hq)
    have hW1_v3 : f1ZIsAnalytic 0 U_v3 (W_1 μ) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩) (h4b2b_f1ZIsAnalytic_of_family hF8_res.1 hμ)
    have hW1adj_v3 : f1ZIsAnalytic 0 U_v3 (f1ZAdjoint 0 (W_1 μ)) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩) (hW1_adj_ana μ hμ)
    intro d q hq
    have h1 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_v3).1 0 1
      (P1 := f1ZAdjoint 0 (W_1 μ)) (P2 := f1ZAdjoint 0 (W_1 μ)) (fun _ _ _ => rfl) hAd_v3 d q hq
    have h2 := (hAssoc_gen U_v3 0 1 0 (f1ZAdjoint 0 (W_1 μ)) (f1ZProd 0 1 (W_1 μ) (ψ1Inv μ P)) (f1ZAdjoint 0 (W_1 μ))
      hW1adj_v3 (by simpa only [zero_add] using h4b2c_f1ZIsAnalytic_prod hA hW1_v3 hψ1InvP_v3) hW1adj_v3 d q hq).symm
    have h3 := h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_v3).1 1 0
      (Q1 := f1ZAdjoint 0 (W_1 μ)) (Q2 := f1ZAdjoint 0 (W_1 μ))
      (fun deg w hw => ((hAssoc_gen U_v3 0 0 1 (f1ZAdjoint 0 (W_1 μ)) (W_1 μ) (ψ1Inv μ P)
          hW1adj_v3 hW1_v3 hψ1InvP_v3 deg w hw).symm).trans
        ((h4b2c_f1ZProd_congr hA (h2_conicTube_basics 0 r_v3).1 0 1 (Q1 := ψ1Inv μ P) (Q2 := ψ1Inv μ P)
          (fun d' z hz => (hF8_res.2.2.1 μ hμ).2.1 d' z ⟨hz.1, hz.2.trans_le hrv3_w3⟩) (fun _ _ _ => rfl) deg w hw).trans
          (h4b2c_f1ZProd_one_left hA 1 hψ1InvP_v3.1 deg w hw)))
      (fun _ _ _ => rfl) d q hq
    exact h1.trans (h2.trans h3)
  exact ⟨hΘ1_auto, hΘ1_diff, hF8_res.1, hW1_adj_ana, hW1_adj_prin, hUu_fam, hUuAdj_fam,
    hUu_adj_eq, hUu_prin, hφ_loc_w2, hψ1_comm_w2, hψ1Inv_comm_v3, hF8_res.2.1⟩

/-- Step 10 helper for `h4b2b_normalized_generator`: build `u1`, `u1Inv` on `W_fin`, verify
all 8 pointwise analyticity/principal/annihilation clauses, and prove joint holomorphy of `u1`. -/
private lemma h4b2b_normgen_step10_u1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG1 : T_g_1_local_model_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω' Ω_1 : Set E_μ} {r0 r_f r_rev r_inv r_w3 r_w2 r_v3 r_v2 r_v1 r_v0 : ℝ}
    {Φ1 Φ1Inv Φ_tot_1 : E_μ → F1PhasePt → F1PhasePt}
    {χ1Inv : E_μ → H3ModQ → H3ModQ} {J1 : E_μ → H3ModQ → ℂ}
    {ψ1 ψ1Inv φ_tot_op φ_tot_opInv : E_μ → F1ZSym → F1ZSym}
    {Φ_rev : ℂ → (ℂ × E_μ) → F1PhasePt → F1PhasePt}
    {U_u W_1 : E_μ → F1ZSym} {u_R u_RInv : E_μ → G1ModForm}
    (hO' : IsOpen Ω') (hΩ'1_top : Ω' ⊆ Ω_1)
    (hrw2_p : 0 < r_w2) (hrv3_p : 0 < r_v3)
    (hrf_le_0 : r_f ≤ r0) (hrw3_rev : r_w3 ≤ r_rev) (hrw3_f : r_w3 ≤ r_f) (hrw2_f : r_w2 ≤ r_f)
    (hrv3_w3 : r_v3 ≤ r_w3) (hrv3_w2 : r_v3 ≤ r_w2) (hrv3_f : r_v3 ≤ r_f)
    (hrv1_v2 : r_v1 ≤ r_v2) (hrv0_v1 : r_v0 ≤ r_v1) (hrv0_v3 : r_v0 ≤ r_v3) (hrv0_w2 : r_v0 ≤ r_w2)
    (hψ1_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1 μ) (Φ1 μ))
    (hψ1Inv_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1Inv μ) (Φ1Inv μ))
    (hΦ1_maps_w2_w3 : ∀ μ ∈ Ω', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_w2) (h2ConicTube 0 r_w3))
    (hΦ1Inv_maps_w3_inv : ∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) (h2ConicTube 0 r_w3) (h2ConicTube 0 r_inv))
    (hΦ1Inv_maps_v3_w2 : ∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) (h2ConicTube 0 r_v3) (h2ConicTube 0 r_w2))
    (hΦrev_at1 : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_rev, Φ_rev 1 (1, μ) q = Φ1Inv μ q)
    (hφ_loc_w2 : ∀ μ ∈ Ω', f1IsLocalOpMap (h2ConicTube 0 r_w3) (h2ConicTube 0 r_w2) (φ_tot_op μ) (fun f q => f (Φ_tot_1 μ q)))
    (hφ_tot_opInv_sh : ∀ μ ∈ Ω', f1IsSheafLocalOpMap (h2ConicTube 0 r_inv) (h2ConicTube 0 r_w3) (φ_tot_opInv μ) (Φ_rev 1 (1, μ)))
    (hUu_fam : h2FamilyIsAnalytic 0 Ω' (h2ConicTube 0 r_w2) U_u)
    (hUu_prin : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_w2, f1Principal 0 (U_u μ) q = 1)
    (hW1_adj_ana : ∀ μ ∈ Ω', f1ZIsAnalytic 0 (h2ConicTube 0 r_w3) (f1ZAdjoint 0 (W_1 μ)))
    (hW1_adj_prin : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_w3, f1Principal 0 (f1ZAdjoint 0 (W_1 μ)) q = 1)
    (hψ1_comm_w2 : ∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      f1ZEqOn (h2ConicTube 0 r_w2) (f1ZProd 0 1 (U_u μ) (φ_tot_op μ P)) (f1ZProd 1 0 (ψ1 μ P) (U_u μ)))
    (hψ1Inv_comm_v3 : ∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      f1ZEqOn (h2ConicTube 0 r_v3) (f1ZProd 0 1 (f1ZAdjoint 0 (W_1 μ)) (φ_tot_opInv μ P))
        (f1ZProd 1 0 (ψ1Inv μ P) (f1ZAdjoint 0 (W_1 μ))))
    (huR_ana2 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (u_R μ))
    (huR_lead2 : ∀ μ ∈ Ω', ∀ qt ∈ g1ConeDom (Metric.ball (0 : G1Q) r_v2), u_R μ 0 qt.1 qt.2 = J1 μ qt.1)
    (huR_joint2 : ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E_μ × G1ModPt => u_R p.1 r p.2.1 p.2.2) (Ω' ×ˢ g1ConeDom (Metric.ball (0 : G1Q) r_v2)))
    (huR_ann2 : ∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) (g1Act 1 P g1ModGen) g1ModZero →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (g1Act 1 (φ_tot_op μ P) (u_R μ)) g1ModZero)
    (huRInv_ana2 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (u_RInv μ))
    (huRInv_lead0 : ∀ μ ∈ Ω', ∀ qt ∈ g1ConeDom (Metric.ball (0 : G1Q) r_v0), u_RInv μ 0 qt.1 qt.2 = (J1 μ (χ1Inv μ qt.1))⁻¹)
    (huRInv_ann0 : ∀ μ ∈ Ω', ∀ P : F1ZSym, f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1)) (g1Act 1 P g1ModGen) g1ModZero →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v0)) (g1Act 1 (φ_tot_opInv μ P) (u_RInv μ)) g1ModZero) :
    let V_fin : Set H3ModQ := Metric.ball (0 : H3ModQ) r_v0
    let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_fin ∧ pt.2 ≠ 0}
    let u1 : E_μ → OpModSec := fun μ => h4GermStdModAct (U_u μ) (opModOfH3Form 0 (u_R μ))
    let u1Inv : E_μ → OpModSec := fun μ => h4GermStdModAct (f1ZAdjoint 0 (W_1 μ)) (opModOfH3Form 0 (u_RInv μ))
    (∀ μ ∈ Ω',
      opModIsAnalytic 0 W_fin (u1 μ) ∧
      (∀ pt ∈ W_fin, opModPrincipal 0 (u1 μ) pt.1 pt.2 = J1 μ ![pt.1.1, pt.1.2]) ∧
      opModEqOn W_fin (h4GermStdModAct (ψ1 μ g1OpP0) (u1 μ)) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1 μ (g1OpDq i)) (u1 μ)) (fun _ _ _ => 0)) ∧
      opModIsAnalytic 0 W_fin (u1Inv μ) ∧
      (∀ pt ∈ W_fin, opModPrincipal 0 (u1Inv μ) pt.1 pt.2 = (J1 μ (χ1Inv μ ![pt.1.1, pt.1.2]))⁻¹) ∧
      opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ g1OpP0) (u1Inv μ)) (fun _ _ _ => 0) ∧
      (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ (g1OpDq i)) (u1Inv μ)) (fun _ _ _ => 0))) ∧
    (∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × ((ℂ × ℂ) × ℂ) => u1 p.1 (-(r : ℤ)) p.2.1 p.2.2) (Ω' ×ˢ W_fin)) := by
  intro V_fin W_fin u1 u1Inv
  let U_inv := h2ConicTube 0 r_inv
  let U_w3 := h2ConicTube 0 r_w3
  let U_w2 := h2ConicTube 0 r_w2
  let U_v3 := h2ConicTube 0 r_v3
  have hUu_ana : ∀ μ ∈ Ω', f1ZIsAnalytic 0 U_w2 (U_u μ) := fun μ hμ => h4b2b_f1ZIsAnalytic_of_family hUu_fam hμ
  have hWfin_o : IsOpen W_fin := by
    change IsOpen ((fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) ⁻¹' Metric.ball 0 r_v0 ∩
      Prod.snd ⁻¹' {t : ℂ | t ≠ 0})
    exact (Metric.isOpen_ball.preimage (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  have hWfin_c : ∀ pt ∈ W_fin, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_fin :=
    fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  have hLift_v3 : ∀ pt ∈ W_fin, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_v3 := fun pt hpt => by
    rw [show U_v3 = g1Tube (Metric.ball (0 : G1Q) r_v3) r_v3 r_v3 from h4b2b_h2ConicTube_eq_g1Tube hrv3_p]
    exact ⟨hpt.2, Metric.ball_subset_ball hrv0_v3 (by simpa [g1BaseQ, V_fin] using hpt.1), by simp [hrv3_p], by simp [hrv3_p], by simp [hrv3_p]⟩
  have hLift_w2 : ∀ pt ∈ W_fin, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_w2 := fun pt hpt =>
    ⟨(hLift_v3 pt hpt).1, (hLift_v3 pt hpt).2.trans_le hrv3_w2⟩
  have hLaws_w2 := hA.2.2.1 U_w2 W_fin (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 hWfin_o hWfin_c hLift_w2
  have hLaws_v3 := hA.2.2.1 U_v3 W_fin (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1 hWfin_o hWfin_c hLift_v3
  have hSet_fin : opModToH3Set W_fin = g1ConeDom V_fin := by
    ext ⟨q, t⟩; simp [opModToH3Set, W_fin, g1ConeDom, V_fin, show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
  have hFormOf0 : ∀ f : G1ModForm, opModToH3Form 0 (opModOfH3Form 0 f) = f := fun f => by
    funext r q t; simp [opModToH3Form, opModOfH3Form,
      show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
  have hMod_mono : ∀ (f : G1ModForm), g1ModIsAnalytic 0 (g1ConeDom (Metric.ball 0 r_v2)) f →
      opModIsAnalytic 0 W_fin (opModOfH3Form 0 f) := fun f hf => by
    refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ 0 by omega], ?_⟩
    rw [hSet_fin, hFormOf0]
    have hsub : g1ConeDom V_fin ⊆ g1ConeDom (Metric.ball 0 r_v2) :=
      fun _ h => ⟨Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2) h.1, h.2⟩
    exact ⟨(Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
      fun _ h _ hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
      fun r => ⟨(hf.2.2.2.1 r).1.mono hsub, fun qt hqt c hc => (hf.2.2.2.1 r).2 qt (hsub hqt) c hc⟩,
      fun K hK hKs => hf.2.2.2.2 K hK (hKs.trans hsub)⟩
  have huR_op : ∀ μ ∈ Ω', opModIsAnalytic 0 W_fin (opModOfH3Form 0 (u_R μ)) := fun μ hμ => hMod_mono _ (huR_ana2 μ hμ)
  have huRInv_op : ∀ μ ∈ Ω', opModIsAnalytic 0 W_fin (opModOfH3Form 0 (u_RInv μ)) := fun μ hμ => hMod_mono _ (huRInv_ana2 μ hμ)
  have hZero_ana : opModIsAnalytic 1 W_fin (fun _ _ _ => 0) := by
    refine ⟨fun _ _ _ _ => rfl, ?_, fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ hqt => hqt.2,
      fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
      fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩
    rw [hSet_fin]; exact (Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hu1_ann_gen : ∀ μ ∈ Ω', ∀ P : F1ZSym,
      f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) (g1Act 1 P g1ModGen) g1ModZero →
      opModEqOn W_fin (h4GermStdModAct (ψ1 μ P) (u1 μ)) (fun _ _ _ => 0) := by
    intro μ hμ P hP_all hP_ann
    have hP_w3 := h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => h.1) hP_all
    have hψ1P_w2 : f1ZIsAnalytic 1 U_w2 (ψ1 μ P) :=
      ((hψ1_sh μ (hΩ'1_top hμ) U_w3 U_w2
        (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw3_f.trans hrf_le_0)⟩)
        (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw2_f.trans hrf_le_0)⟩)
        (hΦ1_maps_w2_w3 μ hμ)).2.2.2.2.1 1 P hP_w3).1
    have hφP_w2 : f1ZIsAnalytic 1 U_w2 (φ_tot_op μ P) := ((hφ_loc_w2 μ hμ).2.2.2.2.1 1 P hP_w3).1
    have hZero_op : opModEqOn W_fin (h4GermStdModAct (φ_tot_op μ P) (opModOfH3Form 0 (u_R μ))) (fun _ _ _ => 0) := by
      have hStd := hA.1.2.2 V_fin r_w2 r_w2 W_fin 1 0 (φ_tot_op μ P) (opModOfH3Form 0 (u_R μ))
        Metric.isOpen_ball hrw2_p hrw2_p hWfin_o (fun _ h => ⟨h.2, h.1⟩)
        (h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w2) (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
          (fun pt hpt => by rw [show U_w2 = g1Tube (Metric.ball 0 r_w2) r_w2 r_w2 from h4b2b_h2ConicTube_eq_g1Tube hrw2_p]
                            exact ⟨hpt.1, Metric.ball_subset_ball hrv0_w2 hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩)
          hφP_w2) (huR_op μ hμ)
      intro d pt hpt
      refine (hStd d pt hpt).trans ?_
      simp only [opStdModAct, opModOfH3Form, add_zero, hFormOf0, h4b2b_h3Act_eq_g1Act]
      split_ifs with hle
      · exact huR_ann2 μ hμ P hP_all hP_ann (1 - d).toNat (![pt.1.1, pt.1.2], pt.2)
          ⟨Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2) hpt.1, hpt.2⟩
      · rfl
    intro d pt hpt
    have h1 := (hLaws_w2.2.2.2.1 1 0 0 (ψ1 μ P) (U_u μ) (opModOfH3Form 0 (u_R μ)) hψ1P_w2 (hUu_ana μ hμ) (huR_op μ hμ) d pt hpt).symm
    have h2 := hLaws_w2.1 1 0 (f1ZProd 1 0 (ψ1 μ P) (U_u μ)) (f1ZProd 0 1 (U_u μ) (φ_tot_op μ P))
      (opModOfH3Form 0 (u_R μ)) (opModOfH3Form 0 (u_R μ))
      (by simpa only [add_zero] using h4b2c_f1ZIsAnalytic_prod hA hψ1P_w2 (hUu_ana μ hμ))
      (by simpa only [zero_add] using h4b2c_f1ZIsAnalytic_prod hA (hUu_ana μ hμ) hφP_w2)
      (huR_op μ hμ) (huR_op μ hμ) (fun deg w hw => (hψ1_comm_w2 μ hμ P hP_all deg w hw).symm) (fun _ _ _ => rfl) d pt hpt
    have h3 := hLaws_w2.2.2.2.1 0 1 0 (U_u μ) (φ_tot_op μ P) (opModOfH3Form 0 (u_R μ)) (hUu_ana μ hμ) hφP_w2 (huR_op μ hμ) d pt hpt
    have h4 := hLaws_w2.1 0 1 (U_u μ) (U_u μ) (h4GermStdModAct (φ_tot_op μ P) (opModOfH3Form 0 (u_R μ))) (fun _ _ _ => 0)
      (hUu_ana μ hμ) (hUu_ana μ hμ) (hLaws_w2.2.1 1 0 (φ_tot_op μ P) (opModOfH3Form 0 (u_R μ)) hφP_w2 (huR_op μ hμ)) hZero_ana
      (fun _ _ _ => rfl) hZero_op d pt hpt
    have h5 : h4GermStdModAct (U_u μ) (fun _ _ _ => 0) d pt.1 pt.2 = 0 := by
      have hsm := hLaws_w2.2.2.2.2.2.2.2.1 0 1 (0 : ℂ) (U_u μ) (fun _ _ _ => 0) (hUu_ana μ hμ) hZero_ana d pt hpt
      have hz0 : opModSmul (0 : ℂ) (fun _ _ _ => 0) = (fun _ _ _ => 0) := by funext _ _ _; simp [opModSmul]
      rw [hz0] at hsm; simpa [opModSmul] using hsm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hu1Inv_ann_gen : ∀ μ ∈ Ω', ∀ P : F1ZSym,
      f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1)) (g1Act 1 P g1ModGen) g1ModZero →
      opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ P) (u1Inv μ)) (fun _ _ _ => 0) := by
    intro μ hμ P hP_all hP_ann
    have hP_w2 := h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => h.1) hP_all
    have hP_inv := h4b2c_f1ZIsAnalytic_mono_set hA (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 (fun _ h => h.1) hP_all
    have hψ1IP_v3 : f1ZIsAnalytic 1 U_v3 (ψ1Inv μ P) :=
      ((hψ1Inv_sh μ (hΩ'1_top hμ) U_w2 U_v3
        (h2_conicTube_basics 0 r_w2).1 (h2_conicTube_basics 0 r_w2).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrw2_f.trans hrf_le_0)⟩)
        (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1 (fun _ h => ⟨h.1, h.2.trans_le (hrv3_f.trans hrf_le_0)⟩)
        (hΦ1Inv_maps_v3_w2 μ hμ)).2.2.2.2.1 1 P hP_w2).1
    have hφIP_v3 : f1ZIsAnalytic 1 U_v3 (φ_tot_opInv μ P) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩)
        ((hφ_tot_opInv_sh μ hμ U_inv U_w3
          (h2_conicTube_basics 0 r_inv).1 (h2_conicTube_basics 0 r_inv).2.1 Set.Subset.rfl
          (h2_conicTube_basics 0 r_w3).1 (h2_conicTube_basics 0 r_w3).2.1 Set.Subset.rfl
          (fun q hq => by rw [hΦrev_at1 μ hμ q ⟨hq.1, hq.2.trans_le hrw3_rev⟩]; exact hΦ1Inv_maps_w3_inv μ hμ hq)).2.2.2.2.1 1 P hP_inv).1
    have hW1adj_v3 : f1ZIsAnalytic 0 U_v3 (f1ZAdjoint 0 (W_1 μ)) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩) (hW1_adj_ana μ hμ)
    have hZero_op : opModEqOn W_fin (h4GermStdModAct (φ_tot_opInv μ P) (opModOfH3Form 0 (u_RInv μ))) (fun _ _ _ => 0) := by
      have hStd := hA.1.2.2 V_fin r_v3 r_v3 W_fin 1 0 (φ_tot_opInv μ P) (opModOfH3Form 0 (u_RInv μ))
        Metric.isOpen_ball hrv3_p hrv3_p hWfin_o (fun _ h => ⟨h.2, h.1⟩)
        (h4b2c_f1ZIsAnalytic_mono_set hA (U := U_v3) (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
          (fun pt hpt => by rw [show U_v3 = g1Tube (Metric.ball 0 r_v3) r_v3 r_v3 from h4b2b_h2ConicTube_eq_g1Tube hrv3_p]
                            exact ⟨hpt.1, Metric.ball_subset_ball hrv0_v3 hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩)
          hφIP_v3) (huRInv_op μ hμ)
      intro d pt hpt
      refine (hStd d pt hpt).trans ?_
      simp only [opStdModAct, opModOfH3Form, add_zero, hFormOf0, h4b2b_h3Act_eq_g1Act]
      split_ifs with hle
      · exact huRInv_ann0 μ hμ P hP_all hP_ann (1 - d).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
      · rfl
    intro d pt hpt
    have h1 := (hLaws_v3.2.2.2.1 1 0 0 (ψ1Inv μ P) (f1ZAdjoint 0 (W_1 μ)) (opModOfH3Form 0 (u_RInv μ)) hψ1IP_v3 hW1adj_v3 (huRInv_op μ hμ) d pt hpt).symm
    have h2 := hLaws_v3.1 1 0 (f1ZProd 1 0 (ψ1Inv μ P) (f1ZAdjoint 0 (W_1 μ))) (f1ZProd 0 1 (f1ZAdjoint 0 (W_1 μ)) (φ_tot_opInv μ P))
      (opModOfH3Form 0 (u_RInv μ)) (opModOfH3Form 0 (u_RInv μ))
      (by simpa only [add_zero] using h4b2c_f1ZIsAnalytic_prod hA hψ1IP_v3 hW1adj_v3)
      (by simpa only [zero_add] using h4b2c_f1ZIsAnalytic_prod hA hW1adj_v3 hφIP_v3)
      (huRInv_op μ hμ) (huRInv_op μ hμ) (fun deg w hw => (hψ1Inv_comm_v3 μ hμ P hP_all deg w hw).symm) (fun _ _ _ => rfl) d pt hpt
    have h3 := hLaws_v3.2.2.2.1 0 1 0 (f1ZAdjoint 0 (W_1 μ)) (φ_tot_opInv μ P) (opModOfH3Form 0 (u_RInv μ)) hW1adj_v3 hφIP_v3 (huRInv_op μ hμ) d pt hpt
    have h4 := hLaws_v3.1 0 1 (f1ZAdjoint 0 (W_1 μ)) (f1ZAdjoint 0 (W_1 μ))
      (h4GermStdModAct (φ_tot_opInv μ P) (opModOfH3Form 0 (u_RInv μ))) (fun _ _ _ => 0)
      hW1adj_v3 hW1adj_v3 (hLaws_v3.2.1 1 0 (φ_tot_opInv μ P) (opModOfH3Form 0 (u_RInv μ)) hφIP_v3 (huRInv_op μ hμ)) hZero_ana
      (fun _ _ _ => rfl) hZero_op d pt hpt
    have h5 : h4GermStdModAct (f1ZAdjoint 0 (W_1 μ)) (fun _ _ _ => 0) d pt.1 pt.2 = 0 := by
      have hsm := hLaws_v3.2.2.2.2.2.2.2.1 0 1 (0 : ℂ) (f1ZAdjoint 0 (W_1 μ)) (fun _ _ _ => 0) hW1adj_v3 hZero_ana d pt hpt
      have hz0 : opModSmul (0 : ℂ) (fun _ _ _ => 0) = (fun _ _ _ => 0) := by funext _ _ _; simp [opModSmul]
      rw [hz0] at hsm; simpa [opModSmul] using hsm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  refine ⟨fun μ hμ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hLaws_w2.2.1 0 0 (U_u μ) (opModOfH3Form 0 (u_R μ)) (hUu_ana μ hμ) (huR_op μ hμ)
  · intro pt hpt
    rw [hLaws_w2.2.2.2.2.2.2.2.2 (U_u μ) (opModOfH3Form 0 (u_R μ)) (hUu_ana μ hμ) (huR_op μ hμ) pt hpt,
      hUu_prin μ hμ _ (hLift_w2 pt hpt), one_mul]
    simpa [opModPrincipal, opModOfH3Form] using huR_lead2 μ hμ (![pt.1.1, pt.1.2], pt.2)
      ⟨Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2) hpt.1, hpt.2⟩
  · exact hu1_ann_gen μ hμ g1OpP0 hG1.1.2.2.1 (hG1.1.2.1 _ Metric.isOpen_ball).2.1
  · intro i; exact hu1_ann_gen μ hμ (g1OpDq i) (hG1.1.2.2.2.1 i) ((hG1.1.2.1 _ Metric.isOpen_ball).2.2.1 i)
  · have hW1adj_v3 : f1ZIsAnalytic 0 U_v3 (f1ZAdjoint 0 (W_1 μ)) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩) (hW1_adj_ana μ hμ)
    exact hLaws_v3.2.1 0 0 (f1ZAdjoint 0 (W_1 μ)) (opModOfH3Form 0 (u_RInv μ)) hW1adj_v3 (huRInv_op μ hμ)
  · intro pt hpt
    have hW1adj_v3 : f1ZIsAnalytic 0 U_v3 (f1ZAdjoint 0 (W_1 μ)) :=
      h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w3) (h2_conicTube_basics 0 r_v3).1 (h2_conicTube_basics 0 r_v3).2.1
        (fun _ h => ⟨h.1, h.2.trans_le hrv3_w3⟩) (hW1_adj_ana μ hμ)
    rw [hLaws_v3.2.2.2.2.2.2.2.2 (f1ZAdjoint 0 (W_1 μ)) (opModOfH3Form 0 (u_RInv μ)) hW1adj_v3 (huRInv_op μ hμ) pt hpt,
      hW1_adj_prin μ hμ _ ⟨(hLift_v3 pt hpt).1, (hLift_v3 pt hpt).2.trans_le hrv3_w3⟩, one_mul]
    simpa [opModPrincipal, opModOfH3Form] using huRInv_lead0 μ hμ (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
  · exact hu1Inv_ann_gen μ hμ g1OpP0 hG1.1.2.2.1 (hG1.1.2.1 _ Metric.isOpen_ball).2.1
  · intro i; exact hu1Inv_ann_gen μ hμ (g1OpDq i) (hG1.1.2.2.2.1 i) ((hG1.1.2.1 _ Metric.isOpen_ball).2.2.1 i)
  · have hAct_joint := h4b2b_joint_g1Act_ana hG1 hO' Metric.isOpen_ball hrw2_p hrw2_p
      (fun l x hx => (hUu_fam.1.2.2.2.2 l).1 x ⟨hx.1, by
        rw [h4b2b_h2ConicTube_eq_g1Tube hrw2_p]
        exact ⟨hx.2.1, Metric.ball_subset_ball hrv0_w2 hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩⟩)
      (fun r0 x hx => huR_joint2 r0 x ⟨hx.1, Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2) hx.2.1, hx.2.2⟩)
    intro r p hp
    have hmap : AnalyticAt ℂ (fun z : E_μ × ((ℂ × ℂ) × ℂ) => (z.1, ((![z.2.1.1, z.2.1.2] : G1Q), z.2.2))) p :=
      h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod
        (h2_analyticAt_fin2 (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))
          (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)))
        (analyticAt_snd.comp analyticAt_snd))
    have hcomp := AnalyticAt.comp (f := fun z : E_μ × ((ℂ × ℂ) × ℂ) => (z.1, ((![z.2.1.1, z.2.1.2] : G1Q), z.2.2)))
      (hAct_joint r (p.1, (![p.2.1.1, p.2.1.2], p.2.2)) ⟨hp.1, hp.2.1, hp.2.2⟩) hmap
    have hev : (fun z : E_μ × ((ℂ × ℂ) × ℂ) => g1Act 0 (U_u z.1) (u_R z.1) r ![z.2.1.1, z.2.1.2] z.2.2) =ᶠ[𝓝 p]
        fun z => u1 z.1 (-(r : ℤ)) z.2.1 z.2.2 := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω' ×ˢ W_fin, (hO'.prod hWfin_o).mem_nhds hp, fun z hz => ?_⟩
      have hStd := hA.1.2.2 V_fin r_w2 r_w2 W_fin 0 0 (U_u z.1) (opModOfH3Form 0 (u_R z.1))
        Metric.isOpen_ball hrw2_p hrw2_p hWfin_o (fun _ h => ⟨h.2, h.1⟩)
        (h4b2c_f1ZIsAnalytic_mono_set hA (U := U_w2) (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
          (fun pt hpt => by rw [show U_w2 = g1Tube (Metric.ball 0 r_w2) r_w2 r_w2 from h4b2b_h2ConicTube_eq_g1Tube hrw2_p]
                            exact ⟨hpt.1, Metric.ball_subset_ball hrv0_w2 hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2⟩)
          (hUu_ana z.1 hz.1)) (huR_op z.1 hz.1) (-(r : ℤ)) z.2 hz.2
      simp only [opStdModAct, opModOfH3Form, add_zero, hFormOf0, h4b2b_h3Act_eq_g1Act,
        show (-(r : ℤ)) ≤ 0 by omega, ↓reduceIte, zero_sub, neg_neg, Int.toNat_natCast] at hStd
      exact hStd.symm
    exact hcomp.congr hev

private theorem h4b2b_normgen_uniform_read
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1) (hG1 : T_g_1_local_model_v1)
    (hActFam : T_g_1_family_act_uniform_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {r_fin r_u r_f : ℝ} {P : E → F1ZSym} {f : E → G1ModForm}
    (hΩ : IsOpen Ω) (hru : 0 < r_u) (hrfu : r_fin ≤ r_u)
    (hV_sub : Metric.ball (0 : G1Q) r_fin ⊆ Metric.ball 0 r_f)
    (hP : h2FamilyIsAnalytic 0 Ω (h2ConicTube 0 r_u) P)
    (hf : ∀ μ ∈ Ω, g1ModIsAnalytic 0 (g1ConeDom (Metric.ball 0 r_f)) (f μ))
    (hJoint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => f x.1 r x.2.1 x.2.2) (Ω ×ˢ g1ConeDom (Metric.ball 0 r_f)))
    (hUniform : ∀ (K_μ : Set E) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω →
      IsCompact K → K ⊆ g1ConeDom (Metric.ball 0 r_f) →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K f M A) :
    let V : Set G1Q := Metric.ball 0 r_fin
    let u : E → OpModSec := fun μ => h4GermStdModAct (P μ) (opModOfH3Form 0 (f μ))
    let a := fun μ => opModToH3Form 0 (u μ)
    (∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => a x.1 r x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V)) ∧
    (∀ (K_μ : Set E) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω →
      IsCompact K → K ⊆ g1ConeDom V →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K a M A) := by
  intro V u a
  let W : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}
  let U := g1Tube V r_u r_u
  have hWo : IsOpen W := by
    change IsOpen ((fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) ⁻¹' V ∩
      Prod.snd ⁻¹' {t : ℂ | t ≠ 0})
    exact (Metric.isOpen_ball.preimage (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  have hW_o : IsOpen (g1ConeDom V) :=
    (Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hU_sub : U ⊆ h2ConicTube 0 r_u := by
    rw [h4b2b_h2ConicTube_eq_g1Tube hru]
    exact fun _ h => ⟨h.1, Metric.ball_subset_ball hrfu h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hW_sub : g1ConeDom V ⊆ g1ConeDom (Metric.ball 0 r_f) :=
    fun _ h => ⟨hV_sub h.1, h.2⟩
  have hPa : ∀ μ ∈ Ω, f1ZIsAnalytic 0 U (P μ) := fun μ hμ =>
    h4b2c_f1ZIsAnalytic_mono_set hA (h4b2b_isOpen_g1Tube Metric.isOpen_ball)
      (h4b2b_isConic_g1Tube _ _ _) hU_sub (h4b2b_f1ZIsAnalytic_of_family hP hμ)
  have hfa : ∀ μ ∈ Ω, g1ModIsAnalytic 0 (g1ConeDom V) (f μ) := fun μ hμ =>
    ⟨hW_o, fun _ h _ hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
      fun r => ⟨((hf μ hμ).2.2.2.1 r).1.mono hW_sub,
        fun qt hqt c hc => ((hf μ hμ).2.2.2.1 r).2 qt (hW_sub hqt) c hc⟩,
      fun K hK hKs => (hf μ hμ).2.2.2.2 K hK (hKs.trans hW_sub)⟩
  have hSet : opModToH3Set W = g1ConeDom V := by
    ext ⟨q, t⟩
    simp [opModToH3Set, W, g1ConeDom, show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
  have hForm : ∀ g : G1ModForm, opModToH3Form 0 (opModOfH3Form 0 g) = g := by
    intro g
    funext r q t
    simp [opModToH3Form, opModOfH3Form,
      show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]
  have hf_op : ∀ μ ∈ Ω, opModIsAnalytic 0 W (opModOfH3Form 0 (f μ)) := by
    intro μ hμ
    refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ 0 by omega], ?_⟩
    rw [hSet, hForm]
    exact hfa μ hμ
  have hRead : ∀ μ ∈ Ω, ∀ qt ∈ g1ConeDom V, ∀ r,
      a μ r qt.1 qt.2 = g1Act 0 (P μ) (f μ) r qt.1 qt.2 := by
    intro μ hμ qt hqt r
    let w := ((qt.1 0, qt.1 1), qt.2)
    have hη : (![qt.1 0, qt.1 1] : G1Q) = qt.1 := funext fun i => by fin_cases i <;> rfl
    have hw : w ∈ W := ⟨hη.symm ▸ hqt.1, hqt.2⟩
    have hStd := hA.1.2.2 V r_u r_u W 0 0 (P μ) (opModOfH3Form 0 (f μ))
      Metric.isOpen_ball hru hru hWo (fun _ h => ⟨h.2, h.1⟩)
      (hPa μ hμ) (hf_op μ hμ) (-(r : ℤ)) w hw
    simp only [a, opModToH3Form, zero_sub]
    simpa only [u, opStdModAct, opModOfH3Form, add_zero, hForm, h4b2b_h3Act_eq_g1Act,
      show (-(r : ℤ)) ≤ 0 by omega, ↓reduceIte, zero_sub, neg_neg, Int.toNat_natCast, w, hη] using hStd
  constructor
  · have hAction := h4b2b_joint_g1Act_ana hG1 (V := V) (m := 0) hΩ Metric.isOpen_ball hru hru
      (fun l x hx => (hP.1.2.2.2.2 l).1 x ⟨hx.1, hU_sub hx.2⟩)
      (fun r x hx => hJoint r x ⟨hx.1, hW_sub hx.2⟩)
    intro r x hx
    exact (hAction r x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ g1ConeDom V, (hΩ.prod hW_o).mem_nhds hx, fun y hy => (hRead y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K_μ K hKμ hKμs hK hKs
    obtain ⟨M, A, hM, hA0, hbd⟩ :=
      hActFam E K_μ V r_u r_u 0 0 P f Metric.isOpen_ball hru hru
        (fun μ hμ => hPa μ (hKμs hμ)) (fun μ hμ => hfa μ (hKμs hμ))
        (fun L hL hLs => hP.2 K_μ L hKμ hKμs hL (hLs.trans hU_sub))
        (fun L hL hLs => hUniform K_μ L hKμ hKμs hL (hLs.trans hW_sub))
        K hK hKs
    refine ⟨M, A, hM, hA0, fun μ hμ => ⟨hM, hA0, fun r qt hqt => ?_⟩⟩
    rw [hRead μ (hKμs hμ) qt (hKs hqt) r]
    exact (hbd μ hμ).2.2 r qt hqt

/-- Core normalized forward & backward generator construction using only coordinate-family
analyticity of `ψ1 μ (f1ZCoordY i)`. -/
private lemma h4b2b_normalized_generator
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4Inv : T_f_4_transport_inv_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG2 : T_g_2_tangent_transport_v1)
    (hH2 : T_h_2_contact_factor_v1)
    (hActFam : T_g_1_family_act_uniform_v1)
    (hRevFam : T_g_2_reverse_family_uniform_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_1 : Set E_μ} {μ0 : E_μ} {r0 : ℝ}
    {Φ1 Φ1Inv : E_μ → F1PhasePt → F1PhasePt}
    {χ1 χ1Inv : E_μ → H3ModQ → H3ModQ} {lam1 J1 : E_μ → H3ModQ → ℂ}
    {ψ1 ψ1Inv : E_μ → F1ZSym → F1ZSym}
    (hOΩ1 : IsOpen Ω_1) (hμ0 : μ0 ∈ Ω_1) (hr0 : 0 < r0)
    (hΦ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hΦ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0))
    (hχ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (_hχ1Inv_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1Inv p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (hlam1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (hJ1_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0))
    (hNorm0 : ∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1)
    (hBase : ∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
      lam1 μ q ≠ 0 ∧ J1 μ q ≠ 0 ∧ (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det ∧
      (χ1 μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1Inv μ (χ1 μ q) = q) ∧
      (χ1Inv μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1 μ (χ1Inv μ q) = q))
    (hPhase : ∀ μ ∈ Ω_1,
      (∀ pt ∈ h2ConicTube 0 r0,
        (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
        (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
        Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
        Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2)) ∧
      (∀ pt ∈ h2ConicTube 0 r0, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ Metric.ball (0 : H3ModQ) r0, ∀ t : ℂ, t ≠ 0 →
        Φ1 μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1 μ q 0, χ1 μ q 1], ![lam1 μ q * t, 0, 0]) ∧
        Φ1Inv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1Inv μ q 0, χ1Inv μ q 1], ![(lam1 μ (χ1Inv μ q))⁻¹ * t, 0, 0])))
    (hψ1_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1 μ) (Φ1 μ))
    (hψ1Inv_sh : ∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1Inv μ) (Φ1Inv μ))
    (hψ1_inv : ∀ μ ∈ Ω_1, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h2ConicTube 0 r0 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h2ConicTube 0 r0 →
      Set.MapsTo (Φ1 μ) V2 V1 → Set.MapsTo (Φ1Inv μ) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψ1Inv μ (ψ1 μ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ1 μ (ψ1Inv μ Q)) Q))
    (hψ1_coord : ∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_1 (h2ConicTube 0 r0) (fun μ => ψ1 μ (f1ZCoordY i))) :
    ∃ (Ω' : Set E_μ) (r_fin : ℝ) (u1 u1Inv : E_μ → OpModSec),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_1 ∧ 0 < r_fin ∧ r_fin ≤ r0 ∧
      let V_fin : Set H3ModQ := Metric.ball (0 : H3ModQ) r_fin
      let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_fin ∧ pt.2 ≠ 0}
      (∀ μ ∈ Ω',
        opModIsAnalytic 0 W_fin (u1 μ) ∧
        (∀ pt ∈ W_fin, opModPrincipal 0 (u1 μ) pt.1 pt.2 = J1 μ ![pt.1.1, pt.1.2]) ∧
        opModEqOn W_fin (h4GermStdModAct (ψ1 μ g1OpP0) (u1 μ)) (fun _ _ _ => 0) ∧
        (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1 μ (g1OpDq i)) (u1 μ)) (fun _ _ _ => 0)) ∧
        opModIsAnalytic 0 W_fin (u1Inv μ) ∧
        (∀ pt ∈ W_fin, opModPrincipal 0 (u1Inv μ) pt.1 pt.2 = (J1 μ (χ1Inv μ ![pt.1.1, pt.1.2]))⁻¹) ∧
        opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ g1OpP0) (u1Inv μ)) (fun _ _ _ => 0) ∧
        (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ (g1OpDq i)) (u1Inv μ)) (fun _ _ _ => 0))) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × ((ℂ × ℂ) × ℂ) => u1 p.1 (-(r : ℤ)) p.2.1 p.2.2) (Ω' ×ˢ W_fin)) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × H3ModPt => opModToH3Form 0 (u1Inv p.1) r p.2.1 p.2.2)
        (Ω' ×ˢ g1ConeDom V_fin)) ∧
      (∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
        IsCompact K → K ⊆ g1ConeDom V_fin →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun μ => opModToH3Form 0 (u1 μ)) M A) ∧
      (∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
        IsCompact K → K ⊆ g1ConeDom V_fin →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun μ => opModToH3Form 0 (u1Inv μ)) M A) ∧
      (∀ (Ω_sub : Set E_μ) (r_in : ℝ),
        IsOpen Ω_sub → μ0 ∈ Ω_sub → Ω_sub ⊆ Ω' → 0 < r_in → r_in ≤ r_fin →
        ∃ (Ω'' : Set E_μ) (r_out : ℝ),
          IsOpen Ω'' ∧ μ0 ∈ Ω'' ∧ Ω'' ⊆ Ω_sub ∧ 0 < r_out ∧ r_out ≤ r_in ∧
          (∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_out) (h2ConicTube 0 r_in)) ∧
          (∀ (m : ℤ) (P : E_μ → F1ZSym),
            h2FamilyIsAnalytic m Ω'' (h2ConicTube 0 r_in) P →
            ∀ l : ℕ, AnalyticOnNhd ℂ
              (fun p : E_μ × F1PhasePt => ψ1 p.1 (P p.1) (m - (l : ℤ)) p.2.1 p.2.2)
              (Ω'' ×ˢ h2ConicTube 0 r_out))) := by
  obtain ⟨Ω_f, r_f, φ_tot, ψ_tot, c_tot, hOΩf, hμ0f, hΩf_1, hrf_pos, hrf_le_0,
    hφtot_ana, hψtot_ana, hctot_ana, hctot_ne, hφtot_0_x, hφtot_at0, hφtot_inv, hφtot_cont,
    hΦ1_at1_symp, hL0_props, hL0_at1⟩ :=
    h4b2b_contact_homotopy hH2 hOΩ1 hμ0 hr0 hΦ1_ana hΦ1Inv_ana hχ1_ana hNorm0 hBase hPhase
  -- Step 4: Nested 10-step radius shrinking on D_t = Metric.ball 0 (3/2)!
  let D_t : Set ℂ := Metric.ball (0 : ℂ) (3 / 2)
  have hKsub : Metric.closedBall (0 : ℂ) (3 / 2) ⊆ Metric.ball (0 : ℂ) (7 / 4) := fun t ht => by
    simp only [Metric.mem_closedBall, Metric.mem_ball] at ht ⊢; linarith
  have hDt_sub : D_t ⊆ Metric.ball (0 : ℂ) (7 / 4) := Metric.ball_subset_closedBall.trans hKsub
  have h0Dt : (0 : ℂ) ∈ D_t := Metric.mem_ball_self (by norm_num)
  have h1Dt : (1 : ℂ) ∈ D_t := by simp only [D_t, Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have hDt_star : f4IsStarTimeDom D_t := ⟨Metric.isOpen_ball, h0Dt, fun t ht σ hσ => by
    have hcv := (convex_ball (0 : ℂ) (3 / 2)) h0Dt ht (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
    simpa only [smul_zero, zero_add, Complex.real_smul] using hcv⟩
  have hstep : ∀ (Ω_in : Set E_μ) (r_out : ℝ), IsOpen Ω_in → μ0 ∈ Ω_in → Ω_in ⊆ Ω_f → 0 < r_out → r_out ≤ r_f →
      ∃ (Ω_n : Set E_μ) (r_n : ℝ), IsOpen Ω_n ∧ μ0 ∈ Ω_n ∧ Ω_n ⊆ Ω_in ∧ 0 < r_n ∧ r_n ≤ r_out ∧
        ∀ t ∈ D_t, ∀ μ ∈ Ω_n, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_n,
          φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧ ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_out :=
    fun Ω_in r_out hO hμ hsub hr hrle => by
      have hdom : Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_in ×ˢ Metric.ball (0 : H2ContactPt) r_out ⊆
          Metric.ball (0 : ℂ) (7 / 4) ×ˢ Ω_f ×ˢ Metric.ball (0 : H2ContactPt) r_f :=
        fun _ hp => ⟨hp.1, hsub hp.2.1, Metric.ball_subset_ball hrle hp.2.2⟩
      obtain ⟨Ω_n, r_n, hOn, hμn, hΩsub, hrnp, hrnle, _, hmaps⟩ := h2_tube_shrink Metric.isOpen_ball hO hμ (by norm_num) hKsub hr hr
        (hφtot_ana.continuousOn.mono hdom) (hψtot_ana.continuousOn.mono hdom)
        (fun t ht μ hμ' => (hφtot_0_x t ht μ (hsub hμ')).1) (fun t ht μ hμ' => (hφtot_0_x t ht μ (hsub hμ')).2)
      exact ⟨Ω_n, r_n, hOn, hμn, hΩsub, hrnp, hrnle, fun t ht μ hμ' x hx => hmaps t (Metric.ball_subset_closedBall ht) μ hμ' x hx⟩
  obtain ⟨Ω1, r_src, hO1, hμ1, h1f, hrsrc_p, hrsrc_f, hm_src⟩ := hstep Ω_f r_f hOΩf hμ0f Set.Subset.rfl hrf_pos le_rfl
  obtain ⟨Ω2, r_tgt, hO2, hμ2, h21, hrtgt_p, hrtgt_src, hm_tgt⟩ := hstep Ω1 r_src hO1 hμ1 h1f hrsrc_p hrsrc_f
  obtain ⟨Ω3, r_rev, hO3, hμ3, h32, hrrev_p, hrrev_tgt, hm_rev⟩ := hstep Ω2 r_tgt hO2 hμ2 (h21.trans h1f) hrtgt_p (hrtgt_src.trans hrsrc_f)
  obtain ⟨Ω4, r_inv, hO4, hμ4, h43, hrinv_p, hrinv_rev, hm_inv⟩ := hstep Ω3 r_rev hO3 hμ3 (h32.trans (h21.trans h1f)) hrrev_p (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f))
  obtain ⟨Ω5, r_w3, hO5, hμ5, h54, hrw3_p, hrw3_inv, hm_w3⟩ := hstep Ω4 r_inv hO4 hμ4 (h43.trans (h32.trans (h21.trans h1f))) hrinv_p (hrinv_rev.trans (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f)))
  obtain ⟨Ω6, r_w2, hO6, hμ6, h65, hrw2_p, hrw2_w3, hm_w2⟩ := hstep Ω5 r_w3 hO5 hμ5 (h54.trans (h43.trans (h32.trans (h21.trans h1f)))) hrw3_p (hrw3_inv.trans (hrinv_rev.trans (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f))))
  obtain ⟨Ω7, r_v3, hO7, hμ7, h76, hrv3_p, hrv3_w2, hm_v3⟩ := hstep Ω6 r_w2 hO6 hμ6 (h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h1f))))) hrw2_p (hrw2_w3.trans (hrw3_inv.trans (hrinv_rev.trans (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f)))))
  obtain ⟨Ω8, r_v2, hO8, hμ8, h87, hrv2_p, hrv2_v3, hm_v2⟩ := hstep Ω7 r_v3 hO7 hμ7 (h76.trans (h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h1f)))))) hrv3_p (hrv3_w2.trans (hrw2_w3.trans (hrw3_inv.trans (hrinv_rev.trans (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f))))))
  obtain ⟨Ω9, r_v1, hO9, hμ9, h98, hrv1_p, hrv1_v2, hm_v1⟩ := hstep Ω8 r_v2 hO8 hμ8 (h87.trans (h76.trans (h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h1f))))))) hrv2_p (hrv2_v3.trans (hrv3_w2.trans (hrw2_w3.trans (hrw3_inv.trans (hrinv_rev.trans (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f)))))))
  obtain ⟨Ω', r_v0, hO', hμ', h'9, hrv0_p, hrv0_v1, hm_v0⟩ := hstep Ω9 r_v1 hO9 hμ9 (h98.trans (h87.trans (h76.trans (h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h1f)))))))) hrv1_p (hrv1_v2.trans (hrv2_v3.trans (hrv3_w2.trans (hrw2_w3.trans (hrw3_inv.trans (hrinv_rev.trans (hrrev_tgt.trans (hrtgt_src.trans hrsrc_f))))))))
  have hΩ'9 : Ω' ⊆ Ω9 := h'9
  have hΩ'8 : Ω' ⊆ Ω8 := hΩ'9.trans h98
  have hΩ'7 : Ω' ⊆ Ω7 := hΩ'8.trans h87
  have hΩ'6 : Ω' ⊆ Ω6 := hΩ'7.trans h76
  have hΩ'5 : Ω' ⊆ Ω5 := hΩ'6.trans h65
  have hΩ'4 : Ω' ⊆ Ω4 := hΩ'5.trans h54
  have hΩ'3 : Ω' ⊆ Ω3 := hΩ'4.trans h43
  have hΩ'2 : Ω' ⊆ Ω2 := hΩ'3.trans h32
  have hΩ'1 : Ω' ⊆ Ω1 := hΩ'2.trans h21
  have hΩ'f : Ω' ⊆ Ω_f := hΩ'1.trans h1f
  have hΩ'1_top : Ω' ⊆ Ω_1 := hΩ'f.trans hΩf_1
  have hrtgt_f : r_tgt ≤ r_f := hrtgt_src.trans hrsrc_f
  have hrrev_f : r_rev ≤ r_f := hrrev_tgt.trans hrtgt_f
  have hrinv_tgt : r_inv ≤ r_tgt := hrinv_rev.trans hrrev_tgt
  have hrinv_f : r_inv ≤ r_f := hrinv_tgt.trans hrtgt_f
  have hrw3_rev : r_w3 ≤ r_rev := hrw3_inv.trans hrinv_rev
  have hrw3_tgt : r_w3 ≤ r_tgt := hrw3_inv.trans hrinv_tgt
  have hrw3_f : r_w3 ≤ r_f := hrw3_tgt.trans hrtgt_f
  have hrw2_inv : r_w2 ≤ r_inv := hrw2_w3.trans hrw3_inv
  have hrw2_tgt : r_w2 ≤ r_tgt := hrw2_w3.trans hrw3_tgt
  have hrw2_f : r_w2 ≤ r_f := hrw2_tgt.trans hrtgt_f
  have hrv3_w3 : r_v3 ≤ r_w3 := hrv3_w2.trans hrw2_w3
  have hrv3_tgt : r_v3 ≤ r_tgt := hrv3_w2.trans hrw2_tgt
  have hrv3_f : r_v3 ≤ r_f := hrv3_tgt.trans hrtgt_f
  have hrv2_w2 : r_v2 ≤ r_w2 := hrv2_v3.trans hrv3_w2
  have hrv2_f : r_v2 ≤ r_f := hrv2_v3.trans hrv3_f
  have hrv1_v3 : r_v1 ≤ r_v3 := hrv1_v2.trans hrv2_v3
  have hrv1_f : r_v1 ≤ r_f := hrv1_v3.trans hrv3_f
  have hrv0_v3 : r_v0 ≤ r_v3 := hrv0_v1.trans hrv1_v3
  have hrv0_w2 : r_v0 ≤ r_w2 := hrv0_v3.trans hrv3_w2
  have hrv0_tgt : r_v0 ≤ r_tgt := hrv0_v3.trans hrv3_tgt
  have hrv0_src : r_v0 ≤ r_src := hrv0_tgt.trans hrtgt_src
  have hrv0_f : r_v0 ≤ r_f := hrv0_tgt.trans hrtgt_f
  -- Step 5: Forward classical tube flows (U_src, U_tgt) and (U_rev, U_inv) + tangent cone flow!
  let U_src := h2ConicTube 0 r_src
  let U_tgt := h2ConicTube 0 r_tgt
  let U_big := h2ConicTube 0 r_f
  let U_rev := h2ConicTube 0 r_rev
  let U_inv := h2ConicTube 0 r_inv
  let U_w3 := h2ConicTube 0 r_w3
  let U_w2 := h2ConicTube 0 r_w2
  let U_v3 := h2ConicTube 0 r_v3
  let U_v0 := h2ConicTube 0 r_v0
  have hFlow_all := h2_contactPath_isClassicalTubeFlow hF6 hDt_star hO' hrtgt_f
    (hφtot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f hp.2.1, hp.2.2⟩)
    (hψtot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f hp.2.1, Metric.ball_subset_ball hrsrc_f hp.2.2⟩)
    (hctot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f hp.2.1, hp.2.2⟩)
    (fun t ht μ hμ x hx => hctot_ne t (hDt_sub ht) μ (hΩ'f hμ) x hx)
    (fun μ hμ x _ => (hφtot_at0 μ (hΩ'f hμ) x).1)
    (fun μ hμ x _ => (hφtot_at0 μ (hΩ'f hμ) x).2)
    (fun t ht μ hμ x hx => ⟨(hm_tgt t ht μ (hΩ'2 hμ) x hx).1,
      (hφtot_inv t (hDt_sub ht) μ (hΩ'f hμ) x (Metric.ball_subset_ball hrtgt_f hx)).1⟩)
    (fun t ht μ hμ z hz => ⟨(hm_src t ht μ (hΩ'1 hμ) z hz).2,
      (hφtot_inv t (hDt_sub ht) μ (hΩ'f hμ) z (Metric.ball_subset_ball hrsrc_f hz)).2⟩)
    (fun t ht μ hμ x hx v => hφtot_cont t (hDt_sub ht) μ (hΩ'f hμ) x hx v)
  have hFlow_inv := (h2_contactPath_isClassicalTubeFlow hF6 hDt_star hO' hrinv_f
    (hφtot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f hp.2.1, hp.2.2⟩)
    (hψtot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f hp.2.1, Metric.ball_subset_ball hrrev_f hp.2.2⟩)
    (hctot_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'f hp.2.1, hp.2.2⟩)
    (fun t ht μ hμ x hx => hctot_ne t (hDt_sub ht) μ (hΩ'f hμ) x hx)
    (fun μ hμ x _ => (hφtot_at0 μ (hΩ'f hμ) x).1)
    (fun μ hμ x _ => (hφtot_at0 μ (hΩ'f hμ) x).2)
    (fun t ht μ hμ x hx => ⟨(hm_inv t ht μ (hΩ'4 hμ) x hx).1,
      (hφtot_inv t (hDt_sub ht) μ (hΩ'f hμ) x (Metric.ball_subset_ball hrinv_f hx)).1⟩)
    (fun t ht μ hμ z hz => ⟨Metric.ball_subset_ball hrtgt_f (hm_rev t ht μ (hΩ'3 hμ) z hz).2,
      (hφtot_inv t (hDt_sub ht) μ (hΩ'f hμ) z (Metric.ball_subset_ball hrrev_f hz)).2⟩)
    (fun t ht μ hμ x hx v => hφtot_cont t (hDt_sub ht) μ (hΩ'f hμ) x hx v)).1
  let Φ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt := fun t μ q =>
    f1ContactSymplect (fun y => h2ToP9Pt (φ_tot t μ (p9ToH2Pt y))) (fun y => c_tot t μ (p9ToH2Pt y)) q
  let Ψ_tot : ℂ → E_μ → F1PhasePt → F1PhasePt := fun t μ z =>
    f1ContactSymplect (fun y => h2ToP9Pt (ψ_tot t μ (p9ToH2Pt y)))
      (fun y => (c_tot t μ (ψ_tot t μ (p9ToH2Pt y)))⁻¹) z
  let H_tot : ℂ → E_μ → F1PhasePt → ℂ := fun t μ q =>
    ∑ i : Fin 3, (Φ_tot t μ q).2 i * deriv (fun τ => (Φ_tot τ μ q).1 i) t
  let B_tot : E_μ → ℂ → F1ZSym := fun μ t => f1OfDrop 1 (f1SkewLift (H_tot t μ))
  let χR : E_μ → ℂ → G1Q → G1Q := fun μ s q => (φ_tot s μ (0, q, 0)).2.1
  let χRInv : E_μ → ℂ → G1Q → G1Q := fun μ s q => (ψ_tot s μ (0, q, 0)).2.1
  let lamR : E_μ → ℂ → G1Q → ℂ := fun μ s q => lam1 μ (s • q)
  let JR : E_μ → ℂ → G1Q → ℂ := fun μ s q => J1 μ (s • q)
  have hEmbQ_norm : ∀ q : G1Q, ‖((0 : ℂ), q, (0 : G1Q))‖ = ‖q‖ := fun q => by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_left (norm_nonneg q), max_eq_right (norm_nonneg q)]
  have hEmbQ_ball : ∀ {r : ℝ} {q : G1Q}, q ∈ Metric.ball (0 : G1Q) r →
      ((0 : ℂ), q, (0 : G1Q)) ∈ Metric.ball (0 : H2ContactPt) r := fun {r} {q} hq => by
    simpa [Metric.mem_ball, dist_zero_right, hEmbQ_norm] using hq
  have hsq_mem_0 : ∀ s ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_f, s • q ∈ Metric.ball (0 : G1Q) r0 :=
    fun s hs q hq => (hL0_props s (hDt_sub hs) μ0 hμ0f q hq).1
  have hφtot_L0 : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_f,
      φ_tot t μ (0, q, 0) = (0, χR μ t q, 0) ∧ ψ_tot t μ (0, q, 0) = (0, χRInv μ t q, 0) ∧
      c_tot t μ (0, q, 0) = (lamR μ t q)⁻¹ := fun t ht μ hμ q hq => by
    have hL := hL0_props t (hDt_sub ht) μ (hΩ'f hμ) q hq
    exact ⟨hL.2.1, hL.2.2.1, hL.2.2.2.1⟩
  have hΦtot_L0 : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ Metric.ball (0 : G1Q) r_f, ∀ s : ℂ, s ≠ 0 →
      Φ_tot t μ (![0, q 0, q 1], ![s, 0, 0]) = (![0, χR μ t q 0, χR μ t q 1], ![lamR μ t q * s, 0, 0]) := by
    intro t ht μ hμ q hq s _
    have hpi : p9ToH2Pt (f1PhaseToContact (![0, q 0, q 1], ![s, 0, 0])) = (0, q, 0) := by
      refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> simp [p9ToH2Pt, f1PhaseToContact]))
    have hL := hφtot_L0 t ht μ hμ q hq
    simp only [Φ_tot, f1ContactSymplect, hpi, hL.1, hL.2.2, inv_inv]
    refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, h2ToP9Pt])
  have hDet_R : ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) r_f,
      lamR μ t q ≠ 0 ∧ JR μ t q ≠ 0 ∧ (JR μ t q) ^ 2 = (g2JacQ (χR μ t) q).det := fun μ hμ t ht q hq => by
    have hL := hL0_props t (hDt_sub ht) μ (hΩ'f hμ) q hq
    have hb := hBase μ (hΩ'1_top hμ) (t • q) hL.1
    exact ⟨hb.1, hb.2.1, hL.2.2.2.2⟩
  have hχR_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χR p.1.1 p.1.2 p.2 i)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_f) := fun i p hp => by
    have h1 := hφtot_ana (p.1.2, p.1.1, (0, p.2, 0)) ⟨hDt_sub hp.1.2, hΩ'f hp.1.1, hEmbQ_ball hp.2⟩
    have hmap : AnalyticAt ℂ (fun z : (E_μ × ℂ) × G1Q => (z.1.2, z.1.1, ((0 : ℂ), z.2, (0 : G1Q)))) p :=
      h2_analyticAt_prod (analyticAt_snd.comp analyticAt_fst)
        (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_snd analyticAt_const)))
    exact ((((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp
      (AnalyticAt.comp (f := fun z : (E_μ × ℂ) × G1Q => (z.1.2, z.1.1, ((0 : ℂ), z.2, (0 : G1Q)))) h1 hmap)
  have hχRInv_ana : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χRInv p.1.1 p.1.2 p.2 i)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_f) := fun i p hp => by
    have h1 := hψtot_ana (p.1.2, p.1.1, (0, p.2, 0)) ⟨hDt_sub hp.1.2, hΩ'f hp.1.1, hEmbQ_ball hp.2⟩
    have hmap : AnalyticAt ℂ (fun z : (E_μ × ℂ) × G1Q => (z.1.2, z.1.1, ((0 : ℂ), z.2, (0 : G1Q)))) p :=
      h2_analyticAt_prod (analyticAt_snd.comp analyticAt_fst)
        (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_snd analyticAt_const)))
    exact ((((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp
      (AnalyticAt.comp (f := fun z : (E_μ × ℂ) × G1Q => (z.1.2, z.1.1, ((0 : ℂ), z.2, (0 : G1Q)))) h1 hmap)
  have hlamR_ana : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lamR p.1.1 p.1.2 p.2)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_f) := fun p hp =>
    AnalyticAt.comp (f := fun z : (E_μ × ℂ) × G1Q => (z.1.1, z.1.2 • z.2))
      (hlam1_ana (p.1.1, p.1.2 • p.2) ⟨hΩ'1_top hp.1.1, hsq_mem_0 p.1.2 hp.1.2 p.2 hp.2⟩)
      (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst) ((analyticAt_snd.comp analyticAt_fst).smul analyticAt_snd))
  have hJR_ana : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => JR p.1.1 p.1.2 p.2)
      ((Ω' ×ˢ D_t) ×ˢ Metric.ball (0 : G1Q) r_f) := fun p hp =>
    AnalyticAt.comp (f := fun z : (E_μ × ℂ) × G1Q => (z.1.1, z.1.2 • z.2))
      (hJ1_ana (p.1.1, p.1.2 • p.2) ⟨hΩ'1_top hp.1.1, hsq_mem_0 p.1.2 hp.1.2 p.2 hp.2⟩)
      (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst) ((analyticAt_snd.comp analyticAt_fst).smul analyticAt_snd))
  have hχR_maps : ∀ {ra rb : ℝ} (hrb : rb ≤ r_f)
      (_ : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb,
        φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra ∧ ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra),
      ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) rb,
        χR μ t q ∈ Metric.ball (0 : G1Q) ra ∧ χRInv μ t q ∈ Metric.ball (0 : G1Q) ra := fun {ra rb} hrb hm μ hμ t ht q hq => by
    have hL := hφtot_L0 t ht μ hμ q (Metric.ball_subset_ball hrb hq)
    have h1 := hm t ht μ hμ (0, q, 0) (hEmbQ_ball hq)
    rw [hL.1, hL.2.1, Metric.mem_ball, dist_zero_right, hEmbQ_norm, Metric.mem_ball, dist_zero_right, hEmbQ_norm] at h1
    simpa [Metric.mem_ball, dist_zero_right] using h1
  have hχR_inv_on : ∀ {ra : ℝ} (hra : ra ≤ r_f)
      (_ : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) ra,
        φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_f ∧ ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_f),
      ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ Metric.ball (0 : G1Q) ra,
        χR μ t q ∈ Metric.ball (0 : G1Q) r_f ∧ χRInv μ t q ∈ Metric.ball (0 : G1Q) r_f ∧
        χRInv μ t (χR μ t q) = q ∧ χR μ t (χRInv μ t q) = q := fun {ra} hra hm μ hμ t ht q hq => by
    have h1 := hχR_maps hra hm μ hμ t ht q hq
    have hL := hφtot_L0 t ht μ hμ q (Metric.ball_subset_ball hra hq)
    have hL1 := hφtot_L0 t ht μ hμ (χR μ t q) h1.1
    have hL2 := hφtot_L0 t ht μ hμ (χRInv μ t q) h1.2
    have hi := hφtot_inv t (hDt_sub ht) μ (hΩ'f hμ) (0, q, 0) (Metric.ball_subset_ball hra (hEmbQ_ball hq))
    rw [hL.1, hL1.2.1] at hi
    have hi1 : χRInv μ t (χR μ t q) = q := congrArg (fun x : H2ContactPt => x.2.1) hi.1
    have hi2 : χR μ t (χRInv μ t q) = q := by
      have h := hi.2; rw [hL.2.1, hL2.1] at h; exact congrArg (fun x : H2ContactPt => x.2.1) h
    exact ⟨h1.1, h1.2, hi1, hi2⟩
  have hFlow_all_f4 : f4IsClassicalTubeFlow D_t Ω' U_src U_tgt U_big H_tot Φ_tot Ψ_tot := hFlow_all.1
  have hTCF_1 := h4b2b_contact_to_tangentConeFlow hrv1_p hrv1_v2 hrv2_v3 hrv3_f
    hFlow_all_f4 (fun _ _ _ _ _ _ => rfl) hFlow_all.2.1 hFlow_all.2.2.1 hFlow_all.2.2.2
    hΦtot_L0 hχR_ana hχRInv_ana hlamR_ana hJR_ana
    (hχR_maps hrv1_f (fun t ht μ hμ x hx => hm_v1 t ht μ (hΩ'9 hμ) x hx))
    (hχR_maps hrv2_f (fun t ht μ hμ x hx => hm_v2 t ht μ (hΩ'8 hμ) x hx))
    (hχR_inv_on hrv3_f (fun t ht μ hμ x hx =>
      ⟨Metric.ball_subset_ball hrw2_f (hm_v3 t ht μ (hΩ'7 hμ) x hx).1,
       Metric.ball_subset_ball hrw2_f (hm_v3 t ht μ (hΩ'7 hμ) x hx).2⟩))
    hDet_R
    (fun μ hμ q _ => ⟨by simp [χR, (hφtot_at0 μ (hΩ'f hμ) _).1], by simp [lamR, (hNorm0 μ (hΩ'1_top hμ)).2.2.1],
      by simp [JR, (hNorm0 μ (hΩ'1_top hμ)).2.2.2]⟩)
  have hTCF_0 := h4b2b_contact_to_tangentConeFlow hrv0_p hrv0_v1 hrv1_v2 hrv2_f
    hFlow_all_f4 (fun _ _ _ _ _ _ => rfl) hFlow_all.2.1 hFlow_all.2.2.1 hFlow_all.2.2.2
    hΦtot_L0 hχR_ana hχRInv_ana hlamR_ana hJR_ana
    (hχR_maps hrv0_f (fun t ht μ hμ x hx => hm_v0 t ht μ hμ x hx))
    (hχR_maps hrv1_f (fun t ht μ hμ x hx => hm_v1 t ht μ (hΩ'9 hμ) x hx))
    (hχR_inv_on hrv2_f (fun t ht μ hμ x hx =>
      ⟨Metric.ball_subset_ball hrv3_f (hm_v2 t ht μ (hΩ'8 hμ) x hx).1,
       Metric.ball_subset_ball hrv3_f (hm_v2 t ht μ (hΩ'8 hμ) x hx).2⟩))
    hDet_R
    (fun μ hμ q _ => ⟨by simp [χR, (hφtot_at0 μ (hΩ'f hμ) _).1], by simp [lamR, (hNorm0 μ (hΩ'1_top hμ)).2.2.1],
      by simp [JR, (hNorm0 μ (hΩ'1_top hμ)).2.2.2]⟩)
  -- Step 6: Two T_g_2 Clause (3) calls with rZ = rTheta = r_v3 on (V_1, V_2, V_3, V_B) and (V_0, V_1, V_2, V_B)!
  have hSub_Bv3 : g1Tube (Metric.ball (0 : G1Q) r_f) r_v3 r_v3 ⊆ h2ConicTube 0 r_f := fun pt hpt => by
    rw [h4b2b_h2ConicTube_eq_g1Tube hrf_pos]
    exact ⟨hpt.1, hpt.2.1, hpt.2.2.1.trans_le hrv3_f, hpt.2.2.2.1.trans_le hrv3_f, hpt.2.2.2.2.trans_le hrv3_f⟩
  have hSkew_v3 : ∀ μ ∈ Ω', ∀ a ∈ D_t, g2IsTangentSkewOp (g1Tube (Metric.ball (0 : G1Q) r_f) r_v3 r_v3) (B_tot μ a) :=
    fun μ hμ a ha =>
      let hsk := hTCF_1.1 μ hμ a ha
      ⟨h4b2c_f1ZIsAnalytic_mono_set hA (h4b2b_isOpen_g1Tube Metric.isOpen_ball) (h4b2b_isConic_g1Tube _ _ _)
          (hSub_Bv3.trans (by rw [h4b2b_h2ConicTube_eq_g1Tube hrf_pos])) hsk.1,
       fun d q hq => hsk.2.1 d q (by rw [← h4b2b_h2ConicTube_eq_g1Tube hrf_pos]; exact hSub_Bv3 hq),
       fun pt hpt => hsk.2.2 pt ⟨by rw [← h4b2b_h2ConicTube_eq_g1Tube hrf_pos]; exact hSub_Bv3 hpt.1, hpt.2⟩⟩
  have hB_ana_v3 : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B_tot p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω' ×ˢ D_t) ×ˢ g1Tube (Metric.ball (0 : G1Q) r_f) r_v3 r_v3) := fun l p hp =>
    AnalyticAt.comp (f := fun z : (E_μ × ℂ) × F1PhasePt => ((z.1.2, z.1.1), z.2))
      ((hFlow_all.2.1.1.2.2.2.2 l).1 ((p.1.2, p.1.1), p.2) ⟨⟨hp.1.2, hp.1.1⟩, hSub_Bv3 hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod (analyticAt_snd.comp analyticAt_fst) (analyticAt_fst.comp analyticAt_fst)) analyticAt_snd)
  have hB_gev_v3 : ∀ (Kμ : Set E_μ) (Ka : Set ℂ) (KU : Set F1PhasePt),
      IsCompact Kμ → Kμ ⊆ Ω' → IsCompact Ka → Ka ⊆ D_t → IsCompact KU → KU ⊆ g1Tube (Metric.ball (0 : G1Q) r_f) r_v3 r_v3 →
      ∃ M A : ℝ, f1DropHasUniformGevrey (Kμ ×ˢ Ka) KU (fun p => f1ToDrop 1 (B_tot p.1 p.2)) M A :=
    fun Kμ Ka KU hKμ hKμs hKa hKas hKU hKUs => by
      obtain ⟨M, A, hM, hA0, hG⟩ := hFlow_all.2.1.2 (Ka ×ˢ Kμ) KU (hKa.prod hKμ) (Set.prod_mono hKas hKμs) hKU (hKUs.trans hSub_Bv3)
      exact ⟨M, A, hM, hA0, fun p hp => hG (p.2, p.1) ⟨hp.2, hp.1⟩⟩
  have hG2_1 := hG2.2.2.1 E_μ Ω' D_t (Metric.ball 0 r_v1) (Metric.ball 0 r_v2) (Metric.ball 0 r_v3) (Metric.ball 0 r_f)
    r_v3 r_v3 B_tot χR χRInv lamR JR hO' (convex_ball (0 : ℂ) (3 / 2)) hrv3_p hrv3_p
    hSkew_v3 hB_ana_v3 hB_gev_v3 hTCF_1.2 hχR_ana hχRInv_ana hlamR_ana hJR_ana
  have hG2_0 := hG2.2.2.1 E_μ Ω' D_t (Metric.ball 0 r_v0) (Metric.ball 0 r_v1) (Metric.ball 0 r_v2) (Metric.ball 0 r_f)
    r_v3 r_v3 B_tot χR χRInv lamR JR hO' (convex_ball (0 : ℂ) (3 / 2)) hrv3_p hrv3_p
    hSkew_v3 hB_ana_v3 hB_gev_v3 hTCF_0.2 hχR_ana hχRInv_ana hlamR_ana hJR_ana
  let u_R : E_μ → G1ModForm := fun μ => g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) g1ModGen 1
  let u_RInv : E_μ → G1ModForm := fun μ => g2TangentEvolInv (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) 1 g1ModGen
  have hGen_ana3 : g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) g1ModGen :=
    (hG1.1.2.1 _ Metric.isOpen_ball).1
  have huR_ana2 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (u_R μ) :=
    fun μ hμ => ((hG2_1.1 μ hμ 0 g1ModGen hGen_ana3).2.1 1 h1Dt).1
  have huR_lead2 : ∀ μ ∈ Ω', ∀ qt ∈ g1ConeDom (Metric.ball (0 : G1Q) r_v2), u_R μ 0 qt.1 qt.2 = J1 μ qt.1 := by
    intro μ hμ qt hqt
    have hL := ((hG2_1.1 μ hμ 0 g1ModGen hGen_ana3).2.1 1 h1Dt).2.1 qt hqt
    dsimp only [u_R] at hL ⊢
    rw [hL]
    simp [g2HalfFormPull, g1ModPiece, g1ModGen, JR]
  have huR_joint2 : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => u_R p.1 r p.2.1 p.2.2) (Ω' ×ˢ g1ConeDom (Metric.ball (0 : G1Q) r_v2)) := by
    have h3c := (hG2_1.2.2.1 0 (fun _ => g1ModGen) (fun _ _ => hGen_ana3)
      (fun r => by
        cases r with
        | zero => exact analyticOnNhd_const (v := (1 : ℂ))
        | succ r => exact analyticOnNhd_const (v := (0 : ℂ)))
      (fun _ _ _ _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun _ _ => ⟨zero_le_one, zero_lt_one, fun r _ _ => by
        cases r with
        | zero => simp [g1ModGen]
        | succ r => simp [g1ModGen]⟩⟩)).1
    intro r p hp
    exact AnalyticAt.comp (f := fun z : E_μ × G1ModPt => ((z.1, (1 : ℂ)), z.2))
      (h3c r ((p.1, 1), p.2) ⟨⟨hp.1, h1Dt⟩, hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_fst analyticAt_const) analyticAt_snd)
  have huRInv_ana2 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (u_RInv μ) :=
    fun μ hμ => (hG2_1.2.2.2.2.1 μ hμ 1 h1Dt 0 g1ModGen hGen_ana3).1
  have huRInv_right1 : ∀ μ ∈ Ω', g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1))
      (g2TangentEvol (B_tot μ) (χR μ) (χRInv μ) (lamR μ) (JR μ) (u_RInv μ) 1) g1ModGen :=
    fun μ hμ => (hG2_1.2.2.2.2.1 μ hμ 1 h1Dt 0 g1ModGen hGen_ana3).2.2
  have huRInv_lead0 : ∀ μ ∈ Ω', ∀ qt ∈ g1ConeDom (Metric.ball (0 : G1Q) r_v0),
      u_RInv μ 0 qt.1 qt.2 = (J1 μ (χ1Inv μ qt.1))⁻¹ := by
    intro μ hμ qt hqt
    have hq_inv1 : χRInv μ 1 qt.1 ∈ Metric.ball (0 : G1Q) r_v1 :=
      (hχR_maps hrv0_f (fun t ht ν hν x hx => hm_v0 t ht ν hν x hx) μ hμ 1 h1Dt qt.1 hqt.1).2
    have hq_inv_eq : χRInv μ 1 qt.1 = χ1Inv μ qt.1 := by
      have h2 := (hL0_at1 μ (hΩ'f hμ) qt.1 (Metric.ball_subset_ball hrv0_f hqt.1)).2
      exact congrArg (fun x : H2ContactPt => x.2.1) h2
    have hq_fwd : χR μ 1 (χRInv μ 1 qt.1) = qt.1 :=
      (hχR_inv_on hrv2_f (fun t ht ν hν x hx =>
        ⟨Metric.ball_subset_ball hrv3_f (hm_v2 t ht ν (hΩ'8 hν) x hx).1,
         Metric.ball_subset_ball hrv3_f (hm_v2 t ht ν (hΩ'8 hν) x hx).2⟩) μ hμ 1 h1Dt qt.1
        (Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2) hqt.1)).2.2.2
    have hlam_ne : lamR μ 1 (χRInv μ 1 qt.1) ≠ 0 :=
      (hDet_R μ hμ 1 h1Dt _ (Metric.ball_subset_ball hrv1_f hq_inv1)).1
    have hEq := huRInv_right1 μ hμ 0 (χRInv μ 1 qt.1, qt.2) ⟨hq_inv1, hqt.2⟩
    have hLead := ((hG2_0.1 μ hμ 0 (u_RInv μ) (huRInv_ana2 μ hμ)).2.1 1 h1Dt).2.1
      (χRInv μ 1 qt.1, qt.2) ⟨hq_inv1, hqt.2⟩
    dsimp only at hLead
    rw [hLead] at hEq
    have hHom := ((huRInv_ana2 μ hμ).2.2.2.1 0).2 qt ⟨Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2) hqt.1, hqt.2⟩
      (lamR μ 1 (χRInv μ 1 qt.1)) hlam_ne
    simp only [g1ModPiece, Nat.cast_zero, sub_zero, zpow_zero, one_mul] at hHom
    simp only [g2HalfFormPull, g1ModPiece, hq_fwd, JR, one_smul, g1ModGen, ite_true] at hEq
    rw [hHom, hq_inv_eq] at hEq
    exact eq_inv_of_mul_eq_one_right hEq
  have hConstJoint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => g1ModGen r p.2.1 p.2.2)
      (Ω' ×ˢ g1ConeDom (Metric.ball (0 : G1Q) r_v3)) := by
    intro r
    cases r with
    | zero => exact analyticOnNhd_const (v := (1 : ℂ))
    | succ r => exact analyticOnNhd_const (v := (0 : ℂ))
  have hConstGev : ∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
      IsCompact K → K ⊆ g1ConeDom (Metric.ball (0 : G1Q) r_v3) →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun _ => g1ModGen) M A := by
    intro K_μ K _ _ _ _
    exact ⟨1, 1, zero_le_one, zero_lt_one, fun _ _ => ⟨zero_le_one, zero_lt_one,
      fun r _ _ => by
        cases r with
        | zero => simp [g1ModGen]
        | succ r => simp [g1ModGen]⟩⟩
  let K_time : Set ℂ := Metric.closedBall 0 1
  have hK_time : IsCompact K_time := isCompact_closedBall _ _
  have hK_time_sub : K_time ⊆ D_t := fun a ha => by
    change dist a (0 : ℂ) ≤ 1 at ha
    change dist a (0 : ℂ) < 3 / 2
    linarith
  have h1_time : (1 : ℂ) ∈ K_time := by
    simp [K_time, Metric.mem_closedBall, dist_zero_right]
  have hRtime : ∀ a ∈ K_time, ∀ x ∈ Set.Icc (0 : ℝ) 1, (x : ℂ) * a ∈ K_time := by
    intro a ha x hx
    change dist a (0 : ℂ) ≤ 1 at ha
    change dist ((x : ℂ) * a) (0 : ℂ) ≤ 1
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    rw [dist_zero_right] at ha
    exact (mul_le_mul_of_nonneg_left ha hx.1).trans (by simpa using hx.2)
  have huR_gev2 : ∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
      IsCompact K → K ⊆ g1ConeDom (Metric.ball (0 : G1Q) r_v2) →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K u_R M A := by
    intro K_μ K hKμ hKμs hK hKs
    obtain ⟨M, A, hM, hA0, hbd⟩ :=
      (hG2_1.2.2.1 0 (fun _ => g1ModGen) (fun _ _ => hGen_ana3) hConstJoint hConstGev).2
        K_μ K_time K hKμ hKμs hK_time hK_time_sub hRtime hK hKs
    exact ⟨M, A, hM, hA0, fun μ hμ => hbd (μ, 1) ⟨hμ, h1_time⟩⟩
  have huRInvFam := hRevFam E_μ hO' (convex_ball (0 : ℂ) (3 / 2)) hrv3_p hrv3_p
    hSkew_v3 hB_ana_v3 hB_gev_v3 hTCF_1.2 hχR_ana hχRInv_ana hlamR_ana hJR_ana
    (d := 0) (n := fun _ => g1ModGen)
    (fun _ _ => (hG1.1.2.1 _ Metric.isOpen_ball).1)
    (fun r => (hConstJoint r).mono (fun _ h => ⟨h.1, Metric.ball_subset_ball hrv2_v3 h.2.1, h.2.2⟩))
    (fun K_μ K hKμ hKμs hK hKs => hConstGev K_μ K hKμ hKμs hK (fun _ h => by
      have hw := hKs h
      exact ⟨Metric.ball_subset_ball hrv2_v3 hw.1, hw.2⟩))
  have huRInv_joint1 : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => u_RInv p.1 r p.2.1 p.2.2) (Ω' ×ˢ g1ConeDom (Metric.ball (0 : G1Q) r_v1)) := by
    intro r p hp
    exact AnalyticAt.comp (f := fun z : E_μ × G1ModPt => ((z.1, (1 : ℂ)), z.2))
      (huRInvFam.1 r ((p.1, 1), p.2) ⟨⟨hp.1, h1Dt⟩, hp.2⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_fst analyticAt_const) analyticAt_snd)
  have huRInv_gev1 : ∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
      IsCompact K → K ⊆ g1ConeDom (Metric.ball (0 : G1Q) r_v1) →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K u_RInv M A := by
    intro K_μ K hKμ hKμs hK hKs
    obtain ⟨M, A, hM, hA0, hbd⟩ :=
      huRInvFam.2 K_μ K_time K hKμ hKμs hK_time hK_time_sub hK hKs
    exact ⟨M, A, hM, hA0, fun μ hμ => hbd (μ, 1) ⟨hμ, h1_time⟩⟩
  -- Step 7: Forward sheaf-local φ_tot_op, reverse T_f_6 Clause (5) flow φ_tot_opInv, and T_f_4 (6e) exact inverse!
  let φ_tot_op : E_μ → F1ZSym → F1ZSym := fun μ =>
    h4TransportSheaf U_src U_tgt (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) 1
  have hFlow_empty : ∀ μ ∈ Ω', f4IsClassicalTubeFlow D_t (Set.univ : Set ℂ) U_src ∅ U_big
      (fun t _ => H_tot t μ) (fun t _ => Φ_tot t μ) (fun t _ => Ψ_tot t μ) := fun μ hμ => by
    rcases hFlow_all.1 with ⟨h1, _, h3, h4, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    refine ⟨h1, isOpen_univ, h3, h4, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, μ, z.2.2))
        (h10 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
      fun t ht _ _ => h11 t ht μ hμ,
      fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, μ, z.2.2))
        (h12 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
      fun p hp => AnalyticAt.comp (f := fun z : ℂ × ℂ × F1PhasePt => (z.1, μ, z.2.2))
        (h13 (p.1, μ, p.2.2) ⟨hp.1, hμ, hp.2.2⟩) (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const (h2_ana_snd_snd p))),
      fun _ _ _ _ _ h => h.elim,
      fun t ht _ _ z hz => h15 t ht μ hμ z hz,
      fun _ _ q hq => h16 μ hμ q hq,
      fun _ _ z hz => h17 μ hμ z hz,
      fun t ht _ _ q hq => h18 t ht μ hμ q hq,
      fun t ht _ _ z hz => h19 t ht μ hμ z hz,
      fun t ht _ _ q hq => h20 t ht μ hμ q hq⟩
  have hFlow_all_empty : f4IsClassicalTubeFlow D_t Ω' U_src ∅ U_big H_tot Φ_tot Ψ_tot := by
    rcases hFlow_all.1 with ⟨h1, h2, h3, h4, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _, h10, h11, h12, h13,
      fun _ _ _ _ _ h => h.elim, h15, h16, h17, h18, h19, h20⟩
  have hLeftInv_tot : ∀ μ ∈ Ω', ∀ t ∈ D_t, ∀ q ∈ U_big, Φ_tot t μ q ∈ U_src → Ψ_tot t μ (Φ_tot t μ q) = q :=
    fun μ hμ t ht q hq _ => by
      have hcq := hctot_ne t (hDt_sub ht) μ (hΩ'f hμ) _ (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)
      dsimp only [Ψ_tot, Φ_tot]
      rw [h2_contactSymplect_comp (ψ_tot t μ) (φ_tot t μ) (fun x => (c_tot t μ (ψ_tot t μ x))⁻¹) (c_tot t μ) hq.1 hcq]
      simp only [f1ContactSymplect]
      have hi := (hφtot_inv t (hDt_sub ht) μ (hΩ'f hμ) _ (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)).1
      change f1ContactToPhase (h2ToP9Pt (ψ_tot t μ (φ_tot t μ (p9ToH2Pt (f1PhaseToContact q)))))
        (((c_tot t μ (ψ_tot t μ (φ_tot t μ (p9ToH2Pt (f1PhaseToContact q)))))⁻¹ * c_tot t μ (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0) = q
      rw [hi, inv_mul_cancel₀ hcq, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
      exact h2_contactToPhase_phaseToContact hq.1
  have hΦ_tot_maps : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ {ra rb : ℝ} (hrb : rb ≤ r_f),
      (∀ x ∈ Metric.ball (0 : H2ContactPt) rb, φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra) →
      Set.MapsTo (Φ_tot t μ) (h2ConicTube 0 rb) (h2ConicTube 0 ra) := fun t ht μ hμ {ra rb} hrb hm q hq => by
    have hxq : p9ToH2Pt (f1PhaseToContact q) ∈ Metric.ball (0 : H2ContactPt) rb := by
      simpa [Metric.mem_ball, dist_zero_right] using hq.2
    have hpm := h2_contactSymplect_pi (φ_tot t μ) (c_tot t μ) hq.1
      (hctot_ne t (hDt_sub ht) μ (hΩ'f hμ) _ (Metric.ball_subset_ball hrb hxq))
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (Φ_tot t μ q)) - 0‖ < ra
    rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hm _ hxq
  have hΨ_tot_maps : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ {ra rb : ℝ} (hrb : rb ≤ r_f) (hra : ra ≤ r_f),
      (∀ x ∈ Metric.ball (0 : H2ContactPt) rb, ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra) →
      Set.MapsTo (Ψ_tot t μ) (h2ConicTube 0 rb) (h2ConicTube 0 ra) := fun t ht μ hμ {ra rb} _ hra hm z hz => by
    have hxz : p9ToH2Pt (f1PhaseToContact z) ∈ Metric.ball (0 : H2ContactPt) rb := by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have hψz := hm _ hxz
    have hpm := h2_contactSymplect_pi (ψ_tot t μ) (fun x => (c_tot t μ (ψ_tot t μ x))⁻¹) hz.1
      (inv_ne_zero (hctot_ne t (hDt_sub ht) μ (hΩ'f hμ) _ (Metric.ball_subset_ball hra hψz)))
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (Ψ_tot t μ z)) - 0‖ < ra
    rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hψz
  have hΦ_tot_eq_Φ1 : ∀ μ ∈ Ω', ∀ q ∈ U_tgt, Φ_tot 1 μ q = Φ1 μ q := fun μ hμ q hq =>
    hΦ1_at1_symp μ (hΩ'f hμ) q ⟨hq.1, hq.2.trans_le hrtgt_f⟩
  have hΨ_tot_eq_Φ1Inv : ∀ μ ∈ Ω', ∀ z ∈ U_rev, Ψ_tot 1 μ z = Φ1Inv μ z := fun μ hμ z hz => by
    have hψ_tgt : Ψ_tot 1 μ z ∈ U_tgt :=
      hΨ_tot_maps 1 h1Dt μ hμ hrrev_f hrtgt_f (fun x hx => (hm_rev 1 h1Dt μ (hΩ'3 hμ) x hx).2) hz
    have hφψ : Φ_tot 1 μ (Ψ_tot 1 μ z) = z := by
      have hxz : p9ToH2Pt (f1PhaseToContact z) ∈ Metric.ball (0 : H2ContactPt) r_rev := by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2
      have hψx := (hm_rev 1 h1Dt μ (hΩ'3 hμ) _ hxz).2
      have hcψ := hctot_ne 1 (hDt_sub h1Dt) μ (hΩ'f hμ) _ (Metric.ball_subset_ball hrtgt_f hψx)
      dsimp only [Φ_tot, Ψ_tot]
      rw [h2_contactSymplect_comp (φ_tot 1 μ) (ψ_tot 1 μ) (c_tot 1 μ) (fun x => (c_tot 1 μ (ψ_tot 1 μ x))⁻¹) hz.1 (inv_ne_zero hcψ)]
      simp only [f1ContactSymplect]
      have hi := (hφtot_inv 1 (hDt_sub h1Dt) μ (hΩ'f hμ) _ (Metric.ball_subset_ball hrrev_f hxz)).2
      change f1ContactToPhase (h2ToP9Pt (φ_tot 1 μ (ψ_tot 1 μ (p9ToH2Pt (f1PhaseToContact z)))))
        ((c_tot 1 μ (ψ_tot 1 μ (p9ToH2Pt (f1PhaseToContact z))) * (c_tot 1 μ (ψ_tot 1 μ (p9ToH2Pt (f1PhaseToContact z))))⁻¹)⁻¹ * z.2 0) = z
      rw [hi, mul_inv_cancel₀ hcψ, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
      exact h2_contactToPhase_phaseToContact hz.1
    have h1 := ((hPhase μ (hΩ'1_top hμ)).1 (Ψ_tot 1 μ z) ⟨hψ_tgt.1, hψ_tgt.2.trans_le (hrtgt_f.trans hrf_le_0)⟩).1
    rw [← hΦ_tot_eq_Φ1 μ hμ _ hψ_tgt, hφψ] at h1
    exact (h1 ⟨hz.1, hz.2.trans_le (hrrev_f.trans hrf_le_0)⟩).symm
  have hT6_fwd := hF6.2.2.2.1 E_μ D_t Ω' U_src U_big H_tot Φ_tot Ψ_tot (fun t ν => B_tot ν t)
    hFlow_all_empty (fun t ht ν hν q hq hΦ => hLeftInv_tot ν hν t ht q hq hΦ) hFlow_all.2.1 hFlow_all.2.2.1
  have hφ_tot_spec : ∀ μ ∈ Ω',
      f1IsSheafLocalOpMap U_src U_tgt (φ_tot_op μ) (Φ_tot 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        Set.MapsTo (Φ_tot 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (φ_tot_op μ P) (f4NormalTransportZ (B_tot μ) (fun t => Φ_tot t μ) (fun t => Ψ_tot t μ) m P 1) := by
    intro μ hμ
    have hB_ana_μ : f4FamilyIsAnalytic 1 (D_t ×ˢ (Set.univ : Set ℂ)) U_big (fun x : ℂ × ℂ => B_tot μ x.1) := by
      refine ⟨⟨hDt_star.1.prod isOpen_univ, (h2_conicTube_basics 0 r_f).1, (h2_conicTube_basics 0 r_f).2.1,
        fun x hx => hFlow_all.2.1.1.2.2.2.1 (x.1, μ) ⟨hx.1, hμ⟩,
        fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : (ℂ × ℂ) × F1PhasePt => ((z.1.1, μ), z.2))
            ((hFlow_all.2.1.1.2.2.2.2 r).1 ((p.1.1, μ), p.2) ⟨⟨hp.1.1, hμ⟩, hp.2⟩)
            (h2_analyticAt_prod (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst) analyticAt_const) analyticAt_snd),
          fun x hx => (hFlow_all.2.1.1.2.2.2.2 r).2 (x.1, μ) ⟨hx.1, hμ⟩⟩⟩,
        fun S K hS hSsub hK hKsub => ?_⟩
      obtain ⟨M, A, hM, hA0, hG⟩ := hFlow_all.2.1.2 ((Prod.fst '' S) ×ˢ {μ}) K
        ((hS.image continuous_fst).prod isCompact_singleton)
        (by rintro ⟨t, ν⟩ ⟨⟨x, hx, rfl⟩, rfl⟩; exact ⟨(hSsub hx).1, hμ⟩) hK hKsub
      exact ⟨M, A, hM, hA0, fun x hx => hG (x.1, μ) ⟨⟨x, hx, rfl⟩, rfl⟩⟩
    exact h4b2_h4TransportSheaf_spec hA hF6 h1Dt (hFlow_empty μ hμ) (hLeftInv_tot μ hμ)
      ⟨(h2_conicTube_basics 0 r_tgt).1, (h2_conicTube_basics 0 r_tgt).2.1,
        fun _ hq => ⟨hq.1, hq.2.trans_le hrtgt_f⟩,
        hΦ_tot_maps 1 h1Dt μ hμ hrtgt_f (fun x hx => (hm_tgt 1 h1Dt μ (hΩ'2 hμ) x hx).1)⟩
      hB_ana_μ (fun t ht q hq => hFlow_all.2.2.1 t ht μ hμ q hq) (fun t ht => hFlow_all.2.2.2 t ht μ hμ)
  -- Step 7b: Reverse classical tube flow, φ_tot_opInv, exact right inverse, and degree-0 family preservation!
  let Φ_rev : ℂ → (ℂ × E_μ) → F1PhasePt → F1PhasePt := fun s x q =>
    f4RevPhi (fun τ => Φ_tot τ x.2) (fun τ => Ψ_tot τ x.2) x.1 s q
  let Ψ_rev : ℂ → (ℂ × E_μ) → F1PhasePt → F1PhasePt := fun s x z =>
    f4RevPsi (fun τ => Φ_tot τ x.2) (fun τ => Ψ_tot τ x.2) x.1 s z
  let B_rev : ℂ → (ℂ × E_μ) → F1ZSym := fun s x => f1ZSmul (-1) (B_tot x.2 (x.1 - s))
  let φ_tot_opInv : E_μ → F1ZSym → F1ZSym := fun μ =>
    h4TransportSheaf U_inv U_w3 (fun s => B_rev s (1, μ)) (fun s => Φ_rev s (1, μ)) (fun s => Ψ_rev s (1, μ)) 1
  obtain ⟨hΦrev_at1, hΦ1Inv_maps_w3_inv, hφ_tot_opInv_spec, hφ_right_inv, hRev_fam0⟩ :=
    h4b2b_normgen_rev_setup (B_tot := B_tot) hA hF4Inv hF6 hO'
      hrtgt_src hrtgt_f hrrev_f hrinv_tgt hrw3_rev hrw3_tgt hrw2_inv hrw2_tgt hrw2_f
      hDt_star hFlow_all_f4 hFlow_inv hFlow_all.2.1 hFlow_all.2.2.1 hFlow_all.2.2.2
      (fun a ha μ hμ z hz => hΨ_tot_maps a ha μ hμ hrrev_f hrtgt_f (fun x hx => (hm_rev a ha μ (hΩ'3 hμ) x hx).2) hz)
      (fun a ha μ hμ z hz => hΦ_tot_maps a ha μ hμ hrinv_f (fun x hx => (hm_inv a ha μ (hΩ'4 hμ) x hx).1) hz)
      (fun μ hμ z hz => hΨ_tot_maps 1 h1Dt μ hμ hrw3_f hrinv_f (fun x hx => (hm_w3 1 h1Dt μ (hΩ'5 hμ) x hx).2) hz)
      (fun μ hμ q hq => hΦ_tot_maps 1 h1Dt μ hμ hrw2_f (fun x hx => (hm_w2 1 h1Dt μ (hΩ'6 hμ) x hx).1) hq)
      hΨ_tot_eq_Φ1Inv hφ_tot_spec
  -- Step 8: Annihilation of u_R by φ_tot_op μ P on V_2 AND annihilation of u_RInv by φ_tot_opInv μ P on V_0!
  have huR_ann2 : ∀ μ ∈ Ω', ∀ P : F1ZSym,
      f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v3)) (g1Act 1 P g1ModGen) g1ModZero →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v2)) (g1Act 1 (φ_tot_op μ P) (u_R μ)) g1ModZero :=
    fun μ hμ P hP_all hP_ann =>
      h4b2b_normgen_ann_fwd (B_tot := B_tot) hA hF1 hF6 hO' h1Dt hrv3_p hrv2_v3 hrv3_tgt hrtgt_src hrv3_f
        hFlow_empty hFlow_all_empty hFlow_all.2.1
        (fun a ha ν hν => hΦ_tot_maps a ha ν hν hrtgt_f (fun x hx => (hm_tgt a ha ν (hΩ'2 hν) x hx).1))
        hT6_fwd.2.1 (fun t0 μ0 q0 ht0 hμ0 hq0 hΦ => (hT6_fwd.2.2 t0 μ0 q0 ht0 hμ0 hq0 hΦ).2.2.2.2.2.2)
        hφ_tot_spec (fun ν hν qt hqt => ((hTCF_1.2 ν hν).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Dt qt.1 hqt.1).1)
        hGen_ana3 huR_ana2
        (fun ν hν a ha d c m₁ m₂ hm₁ hm₂ => (hG2_1.2.1 ν hν a ha d c m₁ m₂ hm₁ hm₂).2)
        hG2_1.2.2.2.2.2.1 hG2_1.2.2.2.2.2.2 hμ hP_all hP_ann
  have huRInv_ann0 : ∀ μ ∈ Ω', ∀ P : F1ZSym,
      f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v1)) (g1Act 1 P g1ModGen) g1ModZero →
      g1ModEqOn (g1ConeDom (Metric.ball (0 : G1Q) r_v0)) (g1Act 1 (φ_tot_opInv μ P) (u_RInv μ)) g1ModZero :=
    fun μ hμ P hP_all hP_ann =>
      h4b2b_normgen_ann_inv (B_tot := B_tot) (Φ_rev := Φ_rev) hA hF1 hF6 hG1 hO'
        hrv3_p hrv1_v3 hrv2_v3 hrv3_w2 hrv3_w3 hrw3_tgt hrtgt_src hrv3_tgt hrv3_f hrv1_f hrv2_f hrv0_f
        hFlow_all_empty hLeftInv_tot hFlow_all.2.1 hFlow_all.2.2.1
        (fun a ha ν hν => hΦ_tot_maps a ha ν hν hrw2_f (fun x hx => (hm_w2 a ha ν (hΩ'6 hν) x hx).1))
        hφ_tot_spec (fun ν hν => (hφ_tot_opInv_spec ν hν).1)
        (fun ν hν q hq => by
          have hEq : Φ_rev 1 (1, ν) q = Φ1Inv ν q := hΦrev_at1 ν hν q ⟨hq.1, hq.2.trans_le hrw3_rev⟩
          rw [hEq]; exact hΦ1Inv_maps_w3_inv ν hν hq)
        hφ_right_inv huRInv_ana2 huRInv_right1
        (fun ν hν => ((hG2_0.1 ν hν 0 (u_RInv ν) (huRInv_ana2 ν hν)).2.1 1 h1Dt).1)
        (fun ν hν m hm => (hG2_0.2.2.2.2.1 ν hν 1 h1Dt 1 m hm).2.1)
        hG2_0.2.2.2.2.2.1 hχR_ana hχRInv_ana hlamR_ana
        (fun ν hν q _ => by simp [χR, (hφtot_at0 ν (hΩ'f hν) _).1])
        (fun ν hν q hq => (hχR_maps hrv0_f (fun t ht η hη x hx => hm_v0 t ht η hη x hx) ν hν 1 h1Dt q hq).2)
        (fun ν hν q hq => (hχR_maps hrv1_f (fun t ht η hη x hx => hm_v1 t ht η (hΩ'9 hη) x hx) ν hν 1 h1Dt q hq).1)
        (fun ν hν t ht q hq => (hχR_maps hrv2_f (fun t ht η hη x hx => hm_v2 t ht η (hΩ'8 hη) x hx) ν hν t ht q hq).2)
        (fun ν hν t ht q hq => (hχR_inv_on hrv2_f (fun t ht η hη x hx =>
          ⟨Metric.ball_subset_ball hrv3_f (hm_v2 t ht η (hΩ'8 hη) x hx).1,
           Metric.ball_subset_ball hrv3_f (hm_v2 t ht η (hΩ'8 hη) x hx).2⟩) ν hν t ht q hq).2.2.2)
        (fun ν hν q hq => (hχR_inv_on hrv2_f (fun t ht η hη x hx =>
          ⟨Metric.ball_subset_ball hrv3_f (hm_v2 t ht η (hΩ'8 hη) x hx).1,
           Metric.ball_subset_ball hrv3_f (hm_v2 t ht η (hΩ'8 hη) x hx).2⟩) ν hν 1 h1Dt q (Metric.ball_subset_ball hrv1_v2 hq)).2.2.1)
        (fun ν hν t ht q hq => (hDet_R ν hν t ht q hq).1)
        hμ hP_all hP_ann
  -- Step 9: Inner-unit comparison Θ_1 = φ_tot_opInv ∘ ψ1 via T_f_8, W_1, U_u, and commutation laws!
  have hΦ1_maps_w2_w3 : ∀ μ ∈ Ω', Set.MapsTo (Φ1 μ) U_w2 U_w3 := fun μ hμ q hq => by
    rw [← hΦ_tot_eq_Φ1 μ hμ q ⟨hq.1, hq.2.trans_le hrw2_tgt⟩]
    exact hΦ_tot_maps 1 h1Dt μ hμ hrw2_f (fun x hx => (hm_w2 1 h1Dt μ (hΩ'6 hμ) x hx).1) hq
  have hΦ1_maps_inv_rev : ∀ μ ∈ Ω', Set.MapsTo (Φ1 μ) U_inv U_rev := fun μ hμ q hq => by
    rw [← hΦ_tot_eq_Φ1 μ hμ q ⟨hq.1, hq.2.trans_le hrinv_tgt⟩]
    exact hΦ_tot_maps 1 h1Dt μ hμ hrinv_f (fun x hx => (hm_inv 1 h1Dt μ (hΩ'4 hμ) x hx).1) hq
  have hΦ1Inv_maps_v3_w2 : ∀ μ ∈ Ω', Set.MapsTo (Φ1Inv μ) U_v3 U_w2 := fun μ hμ q hq => by
    rw [← hΨ_tot_eq_Φ1Inv μ hμ q ⟨hq.1, hq.2.trans_le (hrv3_w3.trans hrw3_rev)⟩]
    exact hΨ_tot_maps 1 h1Dt μ hμ hrv3_f hrw2_f (fun x hx => (hm_v3 1 h1Dt μ (hΩ'7 hμ) x hx).2) hq
  let Θ_1 : E_μ → F1ZSym → F1ZSym := fun μ Q => φ_tot_opInv μ (ψ1 μ Q)
  let W_1 : E_μ → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff Θ_1 μ)
  let U_u : E_μ → F1ZSym := fun μ => φ_tot_op μ (W_1 μ)
  obtain ⟨hΘ1_auto, hΘ1_diff, hW1_fam, hW1_adj_ana, hW1_adj_prin, hUu_fam, hUuAdj_fam,
    hUu_adj_eq, hUu_prin, hφ_loc_w2, hψ1_comm_w2, hψ1Inv_comm_v3, hW1Adj_fam⟩ :=
    h4b2b_normgen_step9_inner (B_tot := B_tot) (Φ_rev := Φ_rev) hA hF1 hF6 hF8 hO' hΩ'1_top
      hrf_le_0 hrtgt_src hrrev_tgt hrrev_f hrinv_f hrw3_rev hrw3_tgt hrw3_f hrw2_inv hrw2_tgt hrw2_f hrv3_w3 hrv3_f
      hΦ1_ana hΦ1Inv_ana (fun μ hμ => (hPhase μ hμ).1) (fun μ hμ => (hPhase μ hμ).2.1)
      hψ1_sh hψ1Inv_sh hψ1_inv hψ1_coord hFlow_all_f4 hFlow_all.2.1 hFlow_all.2.2.1 hLeftInv_tot
      (fun μ hμ => hΦ_tot_maps 1 h1Dt μ hμ hrw2_f (fun x hx => (hm_w2 1 h1Dt μ (hΩ'6 hμ) x hx).1))
      hΦ1_maps_w2_w3 hΦ1_maps_inv_rev hΦ1Inv_maps_w3_inv hΦ1Inv_maps_v3_w2
      hΦrev_at1 hφ_tot_spec (fun μ hμ => (hφ_tot_opInv_spec μ hμ).1) hφ_right_inv hRev_fam0
  -- Step 10: Build u1 and u1Inv on W_fin and assemble final theorem!
  let u1 : E_μ → OpModSec := fun μ => h4GermStdModAct (U_u μ) (opModOfH3Form 0 (u_R μ))
  let u1Inv : E_μ → OpModSec := fun μ => h4GermStdModAct (f1ZAdjoint 0 (W_1 μ)) (opModOfH3Form 0 (u_RInv μ))
  obtain ⟨hu1_ptwise, hu1_joint⟩ :=
    h4b2b_normgen_step10_u1 (Φ_tot_1 := Φ_tot 1) (Φ_rev := Φ_rev) hA hG1 hO' hΩ'1_top
      hrw2_p hrv3_p hrf_le_0 hrw3_rev hrw3_f hrw2_f hrv3_w3 hrv3_w2 hrv3_f hrv1_v2 hrv0_v1 hrv0_v3 hrv0_w2
      hψ1_sh hψ1Inv_sh hΦ1_maps_w2_w3 hΦ1Inv_maps_w3_inv hΦ1Inv_maps_v3_w2
      hΦrev_at1 hφ_loc_w2 (fun μ hμ => (hφ_tot_opInv_spec μ hμ).1)
      hUu_fam hUu_prin hW1_adj_ana hW1_adj_prin hψ1_comm_w2 hψ1Inv_comm_v3
      huR_ana2 huR_lead2 huR_joint2 huR_ann2 huRInv_ana2 huRInv_lead0 huRInv_ann0
  have hV_sub2 : Metric.ball (0 : G1Q) r_v0 ⊆ Metric.ball 0 r_v2 :=
    Metric.ball_subset_ball (hrv0_v1.trans hrv1_v2)
  have hfwd := h4b2b_normgen_uniform_read hA hG1 hActFam hO' hrw2_p hrv0_w2 hV_sub2
    hUu_fam huR_ana2 huR_joint2 huR_gev2
  have hW_sub12 : g1ConeDom (Metric.ball (0 : G1Q) r_v1) ⊆
      g1ConeDom (Metric.ball (0 : G1Q) r_v2) := fun _ h => ⟨Metric.ball_subset_ball hrv1_v2 h.1, h.2⟩
  have huRInv_ana1 : ∀ μ ∈ Ω', g1ModIsAnalytic 0 (g1ConeDom (Metric.ball 0 r_v1)) (u_RInv μ) := by
    intro μ hμ
    exact ⟨(Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
      fun _ h _ hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
      fun r => ⟨((huRInv_ana2 μ hμ).2.2.2.1 r).1.mono hW_sub12,
        fun qt hqt c hc => ((huRInv_ana2 μ hμ).2.2.2.1 r).2 qt (hW_sub12 hqt) c hc⟩,
      fun K hK hKs => (huRInv_ana2 μ hμ).2.2.2.2 K hK (hKs.trans hW_sub12)⟩
  have hrev := h4b2b_normgen_uniform_read hA hG1 hActFam hO' hrw3_p (hrv0_v3.trans hrv3_w3)
    (Metric.ball_subset_ball hrv0_v1) hW1Adj_fam huRInv_ana1 huRInv_joint1 huRInv_gev1
  refine ⟨Ω', r_v0, u1, u1Inv, hO', hμ', hΩ'1_top, hrv0_p, hrv0_f.trans hrf_le_0,
    hu1_ptwise, hu1_joint, hrev.1, hfwd.2, hrev.2, ?_⟩
  intro Ω_sub r_in hOsub hμsub hΩsub hrin_p hrin_le
  exact h4b2b_normgen_joint_psi1 (B_tot := B_tot) (Φ_rev := Φ_rev) hA hF4Inv hF6 hF8
    hΩ'f hΩ'1_top hrv0_w2 hrw2_w3 hrw3_inv hrinv_rev hrrev_tgt hrtgt_src hrsrc_f hrv0_f hrf_le_0
    hφtot_ana hψtot_ana hctot_ana hctot_ne hφtot_at0 hφtot_inv hφtot_cont hstep
    (fun t ht μ hμ z hz => (hm_src t ht μ (hΩ'1 hμ) z hz).2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    hFlow_all_empty hFlow_all.2.1 hFlow_all.2.2.1 hLeftInv_tot
    (fun t ht μ hμ => hΦ_tot_maps t ht μ hμ) (fun t ht μ hμ => hΨ_tot_maps t ht μ hμ)
    hΦ_tot_eq_Φ1 (fun μ hμ q hq => (hΦrev_at1 μ hμ q hq).trans (hΨ_tot_eq_Φ1Inv μ hμ q hq).symm)
    hφ_tot_spec hφ_tot_opInv_spec hψ1_sh hΘ1_auto hΘ1_diff
    (fun _ => rfl) hW1_fam hW1_adj_ana hUu_fam hUuAdj_fam hUu_adj_eq (fun _ => rfl)
    hOsub hμsub hΩsub hrin_p hrin_le

/-- Proof of Appendix H.4 Block B2b1 (`T_h_4b2b1_norm_gen_uniform_v1`). -/
theorem S_h_4b2b1_norm_gen_uniform_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4Inv : T_f_4_transport_inv_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG2 : T_g_2_tangent_transport_v1)
    (hH2 : T_h_2_contact_factor_v1)
    (hActFam : T_g_1_family_act_uniform_v1)
    (hRevFam : T_g_2_reverse_family_uniform_v1) :
    T_h_4b2b1_norm_gen_uniform_v1 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hOΩ1 hμ0 hr0 hΦ1_ana hΦ1Inv_ana hχ1_ana hχ1Inv_ana hlam1_ana hJ1_ana
      hNorm0 hBase hPhase hψ1_sh hψ1Inv_sh hψ1_inv hψ1_coord =>
    h4b2b_normalized_generator hA hF1 hF4Inv hF6 hF8 hG1 hG2 hH2 hActFam hRevFam
      hOΩ1 hμ0 hr0 hΦ1_ana hΦ1Inv_ana hχ1_ana hχ1Inv_ana hlam1_ana hJ1_ana
      hNorm0 hBase hPhase hψ1_sh hψ1Inv_sh hψ1_inv hψ1_coord

end ProjectiveTwistorEinsteinGerms.Cards

end
