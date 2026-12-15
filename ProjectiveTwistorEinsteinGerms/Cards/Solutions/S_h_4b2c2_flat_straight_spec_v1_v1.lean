module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c2_flat_straight_spec_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2c2 (`S_h_4b2c2_flat_straight_spec_v1_v1`)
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



private lemma flatConicSector_open_conic : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd),
   fun _ hq _ hc => mul_ne_zero hc hq⟩


private def flatSpin (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  if a then ![z, 1] else ![1, z]

private def flatSpinDeriv (a : Bool) : Fin 2 → ℂ :=
  if a then ![1, 0] else ![0, 1]

private def flatSpinConst (a : Bool) : Fin 2 → ℂ :=
  if a then ![0, 1] else ![1, 0]

private def flatSkyF (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpin σ.2 q.2) x

private def flatSkyD1 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpinDeriv σ.1) (flatSpin σ.2 q.2) x

private def flatSkyD2 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpinDeriv σ.2) x

private def flatStraightFlow (x : MPt) (σ : P1P1Chart) (s : ℂ) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + s * flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - s * flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - s * flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])

private def flatStraightPhase (x : MPt) (σ : P1P1Chart) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])

private def flatStraightA (x : MPt) (σ : P1P1Chart) : Fin 3 → F1Coord → ℂ
  | 0 => fun y => flatSkyF x σ (y 1, y 2)
  | 1 => fun _ => 0
  | 2 => fun _ => 0

private def flatStraightB (x : MPt) (σ : P1P1Chart) : F1ZSym :=
  f1TwoTermSym (flatStraightA x σ) (fun _ => 0)

private def flatStraightH (x : MPt) (σ : P1P1Chart) (q : F1PhasePt) : ℂ :=
  flatSkyF x σ (q.1 1, q.1 2) * q.2 0

private def flatStraightOp (x : MPt) (σ : P1P1Chart) : F1ZSym → F1ZSym :=
  h4TransportSheaf f1ConicSector f1ConicSector
    (fun _ => flatStraightB x σ) (flatStraightFlow x σ) (fun s => flatStraightFlow x σ (-s)) 1

private lemma flatSky_poly (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyF x σ q =
      rayKodModel (flatSpinConst σ.1) (flatSpinConst σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x * q.1 +
      rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x * q.2 +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * (q.1 * q.2) ∧
    flatSkyD1 x σ q =
      rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * q.2 ∧
    flatSkyD2 x σ q =
      rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * q.1 := by
  have hsp : ∀ (a : Bool) (z : ℂ) (k : Fin 2),
      flatSpin a z k = flatSpinConst a k + flatSpinDeriv a k * z := by
    intro a z k; cases a <;> fin_cases k <;> simp [flatSpin, flatSpinConst, flatSpinDeriv]
  refine ⟨?_, ?_, ?_⟩
  · simp only [flatSkyF, rayKodModel, hsp]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  · simp only [flatSkyD1, rayKodModel, hsp]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  · simp only [flatSkyD2, rayKodModel, hsp]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

private lemma flatSky_linear_x (x y : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyF 0 σ q = 0 ∧ flatSkyD1 0 σ q = 0 ∧ flatSkyD2 0 σ q = 0 ∧
    flatSkyF (x + y) σ q = flatSkyF x σ q + flatSkyF y σ q ∧
    flatSkyD1 (x + y) σ q = flatSkyD1 x σ q + flatSkyD1 y σ q ∧
    flatSkyD2 (x + y) σ q = flatSkyD2 x σ q + flatSkyD2 y σ q ∧
    flatSkyF (-x) σ q = -flatSkyF x σ q ∧
    flatSkyD1 (-x) σ q = -flatSkyD1 x σ q ∧
    flatSkyD2 (-x) σ q = -flatSkyD2 x σ q := by
  have h0 : ∀ l π, rayKodModel l π 0 = 0 := fun l π => by simp [rayKodModel]
  have hadd : ∀ l π, rayKodModel l π (x + y) = rayKodModel l π x + rayKodModel l π y := fun l π => by
    simp only [rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hneg : ∀ l π, rayKodModel l π (-x) = -rayKodModel l π x := fun l π => by
    simp only [rayKodModel, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  exact ⟨h0 _ _, h0 _ _, h0 _ _, hadd _ _, hadd _ _, hadd _ _, hneg _ _, hneg _ _, hneg _ _⟩

private lemma flatSky_fderiv (x : MPt) (σ : P1P1Chart) :
    AnalyticOnNhd ℂ (fun y : F1Coord => flatSkyF x σ (y 1, y 2)) Set.univ ∧
    AnalyticOnNhd ℂ (fun y : F1Coord => flatSkyD1 x σ (y 1, y 2)) Set.univ ∧
    AnalyticOnNhd ℂ (fun y : F1Coord => flatSkyD2 x σ (y 1, y 2)) Set.univ ∧
    (∀ y : F1Coord, HasFDerivAt (fun w : F1Coord => flatSkyF x σ (w 1, w 2))
      (flatSkyD1 x σ (y 1, y 2) • f1Proj 1 + flatSkyD2 x σ (y 1, y 2) • f1Proj 2) y) ∧
    (∀ y : F1Coord, HasFDerivAt (fun w : F1Coord => flatSkyD1 x σ (w 1, w 2))
      (rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x • f1Proj 2) y) ∧
    (∀ y : F1Coord, HasFDerivAt (fun w : F1Coord => flatSkyD2 x σ (w 1, w 2))
      (rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x • f1Proj 1) y) := by
  set c00 := rayKodModel (flatSpinConst σ.1) (flatSpinConst σ.2) x
  set c10 := rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x
  set c01 := rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x
  set c11 := rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x
  have hFeq : (fun w : F1Coord => flatSkyF x σ (w 1, w 2)) =
      fun w => c00 + c10 * w 1 + c01 * w 2 + c11 * (w 1 * w 2) :=
    funext fun w => (flatSky_poly x σ (w 1, w 2)).1
  have hD1eq : (fun w : F1Coord => flatSkyD1 x σ (w 1, w 2)) = fun w => c10 + c11 * w 2 :=
    funext fun w => (flatSky_poly x σ (w 1, w 2)).2.1
  have hD2eq : (fun w : F1Coord => flatSkyD2 x σ (w 1, w 2)) = fun w => c01 + c11 * w 1 :=
    funext fun w => (flatSky_poly x σ (w 1, w 2)).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFeq]; intro y _
    have hy1 := (f1Proj 1).analyticAt y
    have hy2 := (f1Proj 2).analyticAt y
    exact (((analyticAt_const.add (analyticAt_const.mul hy1)).add
      (analyticAt_const.mul hy2)).add (analyticAt_const.mul (hy1.mul hy2)))
  · rw [hD1eq]; intro y _
    exact analyticAt_const.add (analyticAt_const.mul ((f1Proj 2).analyticAt y))
  · rw [hD2eq]; intro y _
    exact analyticAt_const.add (analyticAt_const.mul ((f1Proj 1).analyticAt y))
  · intro y; rw [hFeq]
    have h1 := (f1Proj 1).hasFDerivAt (x := y)
    have h2 := (f1Proj 2).hasFDerivAt (x := y)
    have h := (((hasFDerivAt_const (𝕜 := ℂ) c00 y).fun_add (h1.const_mul c10)).fun_add
      (h2.const_mul c01)).fun_add ((h1.fun_mul h2).const_mul c11)
    have hL : (0 : F1Coord →L[ℂ] ℂ) + c10 • f1Proj 1 + c01 • f1Proj 2 +
        c11 • ((f1Proj 1) y • f1Proj 2 + (f1Proj 2) y • f1Proj 1) =
        flatSkyD1 x σ (y 1, y 2) • f1Proj 1 + flatSkyD2 x σ (y 1, y 2) • f1Proj 2 := by
      ext v
      have hd1 := (flatSky_poly x σ (y 1, y 2)).2.1
      have hd2 := (flatSky_poly x σ (y 1, y 2)).2.2
      simp [hd1, hd2, f1Proj]
      ring
    exact hL ▸ h
  · intro y; rw [hD1eq]
    have h := (hasFDerivAt_const (𝕜 := ℂ) c10 y).fun_add (((f1Proj 2).hasFDerivAt (x := y)).const_mul c11)
    have hL : (0 : F1Coord →L[ℂ] ℂ) + c11 • f1Proj 2 = c11 • f1Proj 2 := zero_add _
    exact hL ▸ h
  · intro y; rw [hD2eq]
    have h := (hasFDerivAt_const (𝕜 := ℂ) c01 y).fun_add (((f1Proj 1).hasFDerivAt (x := y)).const_mul c11)
    have hL : (0 : F1Coord →L[ℂ] ℂ) + c11 • f1Proj 1 = c11 • f1Proj 1 := zero_add _
    exact hL ▸ h

private lemma flatStraight_tubeFlow (x : MPt) (σ : P1P1Chart) :
    f4IsClassicalTubeFlow (Set.univ : Set ℂ) (Set.univ : Set ℂ)
      f1ConicSector f1ConicSector f1ConicSector
      (fun _ _ => flatStraightH x σ) (fun s _ => flatStraightFlow x σ s)
      (fun s _ => flatStraightFlow x σ (-s)) := by
  have hS := flatSky_fderiv x σ
  have hAnaFlow : ∀ (sgn : ℂ),
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ × F1PhasePt => flatStraightFlow x σ (sgn * z.1) z.2.2)
        ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set ℂ) ×ˢ f1ConicSector) := by
    intro sgn z _
    have ht : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => sgn * w.1) z :=
      analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ (ℂ × F1PhasePt)).analyticAt z)
    have hCoord : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => w.2.2.1) z :=
      ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
        ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt z
    have hF : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => flatSkyF x σ (w.2.2.1 1, w.2.2.1 2)) z :=
      AnalyticAt.comp (g := fun y : F1Coord => flatSkyF x σ (y 1, y 2))
        (f := fun w : ℂ × ℂ × F1PhasePt => w.2.2.1) (hS.1 z.2.2.1 trivial) hCoord
    have hD1 : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => flatSkyD1 x σ (w.2.2.1 1, w.2.2.1 2)) z :=
      AnalyticAt.comp (g := fun y : F1Coord => flatSkyD1 x σ (y 1, y 2))
        (f := fun w : ℂ × ℂ × F1PhasePt => w.2.2.1) (hS.2.1 z.2.2.1 trivial) hCoord
    have hD2 : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => flatSkyD2 x σ (w.2.2.1 1, w.2.2.1 2)) z :=
      AnalyticAt.comp (g := fun y : F1Coord => flatSkyD2 x σ (y 1, y 2))
        (f := fun w : ℂ × ℂ × F1PhasePt => w.2.2.1) (hS.2.2.1 z.2.2.1 trivial) hCoord
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => w.2.2.1 i) z := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt z
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => w.2.2.2 i) z := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt z
    refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
    · fin_cases i
      · exact (hy 0).add (ht.mul hF)
      · exact hy 1
      · exact hy 2
    · fin_cases i
      · exact hp 0
      · exact (hp 1).sub ((ht.mul hD1).mul (hp 0))
      · exact (hp 2).sub ((ht.mul hD2).mul (hp 0))
  refine ⟨⟨isOpen_univ, trivial, fun _ _ _ _ => trivial⟩, isOpen_univ,
    flatConicSector_open_conic.1, flatConicSector_open_conic.2,
    flatConicSector_open_conic.1, flatConicSector_open_conic.2,
    flatConicSector_open_conic.1, flatConicSector_open_conic.2,
    Set.Subset.rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Analyticity of H
    intro z _
    have hCoord : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => w.2.2.1) z :=
      ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
        ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt z
    have hF : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => flatSkyF x σ (w.2.2.1 1, w.2.2.1 2)) z :=
      AnalyticAt.comp (g := fun y : F1Coord => flatSkyF x σ (y 1, y 2))
        (f := fun w : ℂ × ℂ × F1PhasePt => w.2.2.1) (hS.1 z.2.2.1 trivial) hCoord
    have hp0 : AnalyticAt ℂ (fun w : ℂ × ℂ × F1PhasePt => w.2.2.2 0) z :=
      ((f1Proj 0).comp
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))))).analyticAt z
    exact hF.mul hp0
  · intro _ _ _ _ _ _ _ _; simp [flatStraightH]; ring
  · simpa [one_mul] using hAnaFlow 1
  · simpa [neg_one_mul] using hAnaFlow (-1)
  · intro s _ _ _ q hq
    refine ⟨hq, ?_⟩
    ext i <;> fin_cases i <;> simp [flatStraightFlow]
  · intro s _ _ _ q hq
    refine ⟨hq, ?_⟩
    ext i <;> fin_cases i <;> simp [flatStraightFlow]
  · intro _ _ q _; ext i <;> fin_cases i <;> simp [flatStraightFlow]
  · intro _ _ q _; ext i <;> fin_cases i <;> simp [flatStraightFlow]
  · intro s _ _ _ q _ c _; ext i <;> fin_cases i <;> simp [flatStraightFlow] <;> ring
  · intro s _ _ _ q _ c _; ext i <;> fin_cases i <;> simp [flatStraightFlow] <;> ring
  · -- Hamiltonian ODE ∂_s Φ = {H, Φ}
    intro s _ _ _ q _ i
    have hH_fd : HasFDerivAt (flatStraightH x σ)
        (flatSkyF x σ (q.1 1, q.1 2) • ((f1Proj 0).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) +
         q.2 0 • ((flatSkyD1 x σ (q.1 1, q.1 2) • f1Proj 1 +
            flatSkyD2 x σ (q.1 1, q.1 2) • f1Proj 2).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord))) q := by
      have h1 := (hS.2.2.2.1 q.1).comp q (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
      have h2 := ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q)
      exact h1.fun_mul h2
    constructor
    · fin_cases i
      · have hfd : HasFDerivAt (fun w : F1PhasePt => (flatStraightFlow x σ s w).1 0)
            (((f1Proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
              s • ((flatSkyD1 x σ (q.1 1, q.1 2) • f1Proj 1 +
                flatSkyD2 x σ (q.1 1, q.1 2) • f1Proj 2).comp
                (ContinuousLinearMap.fst ℂ F1Coord F1Coord))) q :=
          (((f1Proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt (x := q)).fun_add
            (((hS.2.2.2.1 q.1).comp q (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt).const_mul s)
        refine ((hasDerivAt_const s (q.1 0)).fun_add ((hasDerivAt_id s).mul_const (flatSkyF x σ (q.1 1, q.1 2)))).congr_deriv ?_
        simp [f1Poisson, Fin.sum_univ_three, f1DY, f1DP, hH_fd.fderiv, hfd.fderiv]
      · have hfd : HasFDerivAt (fun w : F1PhasePt => (flatStraightFlow x σ s w).1 1)
            ((f1Proj 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
          ((f1Proj 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
        refine (hasDerivAt_const s (q.1 1)).congr_deriv ?_
        simp [f1Poisson, Fin.sum_univ_three, f1DY, f1DP, hH_fd.fderiv, hfd.fderiv]
      · have hfd : HasFDerivAt (fun w : F1PhasePt => (flatStraightFlow x σ s w).1 2)
            ((f1Proj 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
          ((f1Proj 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
        refine (hasDerivAt_const s (q.1 2)).congr_deriv ?_
        simp [f1Poisson, Fin.sum_univ_three, f1DY, f1DP, hH_fd.fderiv, hfd.fderiv]
    · fin_cases i
      · have hfd : HasFDerivAt (fun w : F1PhasePt => (flatStraightFlow x σ s w).2 0)
            ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
          ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
        refine (hasDerivAt_const s (q.2 0)).congr_deriv ?_
        simp [f1Poisson, Fin.sum_univ_three, f1DY, f1DP, hH_fd.fderiv, hfd.fderiv]
      · have hfd : HasFDerivAt (fun w : F1PhasePt => (flatStraightFlow x σ s w).2 1)
            (((f1Proj 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
              (q.2 0 • (((s * rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x) •
                f1Proj 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
               (s * flatSkyD1 x σ (q.1 1, q.1 2)) •
                ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)))) q := by
          have h1 := (((hS.2.2.2.2.1 q.1).comp q (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt).const_mul s).fun_mul
            (((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q))
          have h2 := (((f1Proj 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q)).fun_sub h1
          have hL : (f1Proj 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord) -
              ((s * ((fun w => flatSkyD1 x σ (w 1, w 2)) ∘ Prod.fst) q) •
                  (f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord) +
                ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q •
                  s • ((rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x • f1Proj 2).comp
                    (ContinuousLinearMap.fst ℂ F1Coord F1Coord))) =
              (((f1Proj 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
              (q.2 0 • (((s * rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x) •
                f1Proj 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
               (s * flatSkyD1 x σ (q.1 1, q.1 2)) •
                ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)))) :=
            ContinuousLinearMap.ext fun v => by simp; ring
          exact hL ▸ h2
        refine ((hasDerivAt_const s (q.2 1)).fun_sub
          (((hasDerivAt_id s).mul_const (flatSkyD1 x σ (q.1 1, q.1 2))).mul_const (q.2 0))).congr_deriv ?_
        simp [f1Poisson, Fin.sum_univ_three, f1DY, f1DP, hH_fd.fderiv, hfd.fderiv]; ring
      · have hfd : HasFDerivAt (fun w : F1PhasePt => (flatStraightFlow x σ s w).2 2)
            (((f1Proj 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
              (q.2 0 • (((s * rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x) •
                f1Proj 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
               (s * flatSkyD2 x σ (q.1 1, q.1 2)) •
                ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)))) q := by
          have h1 := (((hS.2.2.2.2.2 q.1).comp q (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt).const_mul s).fun_mul
            (((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q))
          have h2 := (((f1Proj 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q)).fun_sub h1
          have hL : (f1Proj 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord) -
              ((s * ((fun w => flatSkyD2 x σ (w 1, w 2)) ∘ Prod.fst) q) •
                  (f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord) +
                ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q •
                  s • ((rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x • f1Proj 1).comp
                    (ContinuousLinearMap.fst ℂ F1Coord F1Coord))) =
              (((f1Proj 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) -
              (q.2 0 • (((s * rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x) •
                f1Proj 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
               (s * flatSkyD2 x σ (q.1 1, q.1 2)) •
                ((f1Proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)))) :=
            ContinuousLinearMap.ext fun v => by simp; ring
          exact hL ▸ h2
        refine ((hasDerivAt_const s (q.2 2)).fun_sub
          (((hasDerivAt_id s).mul_const (flatSkyD2 x σ (q.1 1, q.1 2))).mul_const (q.2 0))).congr_deriv ?_
        simp [f1Poisson, Fin.sum_univ_three, f1DY, f1DP, hH_fd.fderiv, hfd.fderiv]; ring

private lemma flatStraightOp_spec
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) (x : MPt) (σ : P1P1Chart) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ) ∧
    (∀ i : Fin 3, f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
      (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i))) := by
  have hS := flatSky_fderiv x σ
  have hFlow := flatStraight_tubeFlow x σ
  have hB_ana : f4FamilyIsAnalytic 1 ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set ℂ)) f1ConicSector
      (fun _ => flatStraightB x σ) := by
    refine h4b2_f4FamilyIsAnalytic_twoTerm (U_Y := Set.univ) (a := fun _ => flatStraightA x σ)
      (b := fun _ _ => (0 : ℂ)) isOpen_univ
      flatConicSector_open_conic.1 flatConicSector_open_conic.2 (fun _ _ => trivial) ?_ (fun _ _ => analyticAt_const)
    intro j z _
    fin_cases j
    · exact AnalyticAt.comp (g := fun y : F1Coord => flatSkyF x σ (y 1, y 2))
        (f := fun w : ℂ × F1Coord => w.2) (hS.1 z.2 trivial)
        ((ContinuousLinearMap.snd ℂ ℂ F1Coord).analyticAt z)
    · exact analyticAt_const
    · exact analyticAt_const
  have hB_prin : ∀ (t : ℂ), t ∈ (Set.univ : Set ℂ) → ∀ q ∈ f1ConicSector,
      f1Principal 1 (flatStraightB x σ) q = flatStraightH x σ q := fun _ _ q _ => by
    simp [f1Principal, flatStraightB, f1TwoTermSym, flatStraightH, flatStraightA, Fin.sum_univ_three]
  have hB_skew : ∀ (t : ℂ), t ∈ (Set.univ : Set ℂ) →
      f1ZEqOn f1ConicSector (f1ZAdjoint 1 (flatStraightB x σ)) (f1ZSmul (-1) (flatStraightB x σ)) := by
    intro _ _
    refine h4b2_f1TwoTermSym_skew (U_Y := Set.univ) flatConicSector_open_conic.1 (fun _ _ => trivial)
      (fun j => by fin_cases j; exact hS.1; exact analyticOnNhd_const; exact analyticOnNhd_const)
      analyticOnNhd_const (fun y _ => ?_)
    simp [Fin.sum_univ_three, coordDY, flatStraightA, (hS.2.2.2.1 y).fderiv]
  have hFlow0 : f4IsClassicalTubeFlow (Set.univ : Set ℂ) (Set.univ : Set ℂ)
      f1ConicSector ∅ f1ConicSector
      (fun _ _ => flatStraightH x σ) (fun s _ => flatStraightFlow x σ s)
      (fun s _ => flatStraightFlow x σ (-s)) := by
    rcases hFlow with ⟨h1, h2, h3, h4, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      h10, h11, h12, h13, fun _ _ _ _ _ h => h.elim, h15, h16, h17, h18, h19, h20⟩
  have hSpec := h4b2_h4TransportSheaf_spec hA hF6 (t0 := 1) (Set.mem_univ (1 : ℂ)) hFlow0
    (fun s _ q hq _ => (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s trivial 0 trivial q hq).2)
    ⟨flatConicSector_open_conic.1, flatConicSector_open_conic.2, Set.Subset.rfl, fun _ hq => hq⟩
    hB_ana hB_prin hB_skew
  have hFlow1 : flatStraightFlow x σ 1 = flatStraightPhase x σ := by
    funext q; ext i <;> fin_cases i <;> simp [flatStraightFlow, flatStraightPhase]
  have hSpec1 := hSpec.1
  rw [hFlow1] at hSpec1
  refine ⟨hSpec1, ?_⟩
  have hUniq := (hF4.2.2.2.2.2.1 ℂ Set.univ Set.univ f1ConicSector f1ConicSector f1ConicSector
    (fun _ _ => flatStraightH x σ) (fun s _ => flatStraightFlow x σ s)
    (fun s _ => flatStraightFlow x σ (-s)) (fun _ _ => flatStraightB x σ)
    hFlow hB_ana (fun t ht _ _ q hq => hB_prin t ht q hq)).2.2.2.2.2.2.2.1
  intro i
  let g : ℂ → F1Coord → ℂ := fun s y => (flatStraightFlow x σ s (y, ![1, 0, 0])).1 i
  let A : ℂ → F1ZSym := fun s => f1OfDrop 0 (f1DropQ0 fun q => g s q.1)
  have hg_eq : ∀ s q, g s q.1 = (flatStraightFlow x σ s q).1 i := fun s q => by fin_cases i <;> rfl
  have hg_ana : AnalyticOnNhd ℂ (fun z : ℂ × F1Coord => g z.1 z.2) ((Set.univ : Set ℂ) ×ˢ Set.univ) := by
    intro z _
    have ht := (ContinuousLinearMap.fst ℂ ℂ F1Coord).analyticAt z
    have hF : AnalyticAt ℂ (fun w : ℂ × F1Coord => flatSkyF x σ (w.2 1, w.2 2)) z :=
      AnalyticAt.comp (g := fun y : F1Coord => flatSkyF x σ (y 1, y 2))
        (f := fun w : ℂ × F1Coord => w.2) (hS.1 z.2 trivial)
        ((ContinuousLinearMap.snd ℂ ℂ F1Coord).analyticAt z)
    fin_cases i
    · exact (((f1Proj 0).comp
        (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt z).add (ht.mul hF)
    · exact ((f1Proj 1).comp
        (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt z
    · exact ((f1Proj 2).comp
        (ContinuousLinearMap.snd ℂ ℂ F1Coord)).analyticAt z
  have hA_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (flatStraightA x σ j) Set.univ := fun j => by
    fin_cases j; exact hS.1; exact analyticOnNhd_const; exact analyticOnNhd_const
  have hA_eq := hUniq 0 0 (f1ZCoordY i) A trivial
    (h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 i)
    (h4b2_f4FamilyIsFormalAnalytic_coord (U_Y := Set.univ) isOpen_univ flatConicSector_open_conic.1
      flatConicSector_open_conic.2 (fun _ _ => trivial) hg_ana)
    (fun d q _ => by simp only [A, f1ZCoordY, f1OfDrop, f1DropQ0, g, flatStraightFlow]; fin_cases i <;> simp)
    (fun s _ d hd q hq => by
      have hgs_ana : AnalyticOnNhd ℂ (g s) Set.univ := fun y _ =>
        AnalyticAt.comp (g := fun z : ℂ × F1Coord => g z.1 z.2) (f := fun w : F1Coord => (s, w))
          (hg_ana (s, y) ⟨trivial, trivial⟩) (analyticAt_const.prod analyticAt_id)
      have hComm := h4b2_f1ZComm_twoTerm_coord (U_Y := Set.univ) (b := fun _ => (0 : ℂ))
        flatConicSector_open_conic.1 (fun _ _ => trivial) hA_ana (analyticOnNhd_const (v := (0 : ℂ)))
        hgs_ana d q hq
      dsimp only [flatStraightB, A]; rw [hComm]
      by_cases hd0 : d = 0
      · subst hd0
        have hODE := (hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s trivial 0 trivial q hq i).1
        have hEqP : f1Poisson (flatStraightH x σ) (fun w => (flatStraightFlow x σ s w).1 i) q =
            ∑ k : Fin 3, flatStraightA x σ k q.1 * coordDY k (g s) q.1 := by
          simp only [f1Poisson]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hkp := h4b2_f1DP_of_linearP (U_Y := Set.univ) (f := flatStraightH x σ)
            flatConicSector_open_conic.1 (fun _ _ => trivial) hA_ana
            (fun w _ => by simp [flatStraightH, flatStraightA, Fin.sum_univ_three]) k hq
          have hky := h4b2_f1DY_of_coord (U_Y := Set.univ) (f := fun w => (flatStraightFlow x σ s w).1 i)
            flatConicSector_open_conic.1 (fun _ _ => trivial) hgs_ana (fun w _ => (hg_eq s w).symm) k hq
          have hqp := h4b2_f1DP_of_coord (U_Y := Set.univ) (f := fun w => (flatStraightFlow x σ s w).1 i)
            flatConicSector_open_conic.1 (fun _ _ => trivial) hgs_ana (fun w _ => (hg_eq s w).symm) k hq
          rw [hkp, hky, hqp, mul_zero, sub_zero]
        simpa [A, f1OfDrop, f1DropQ0, hg_eq, hEqP] using hODE
      · have hne : (0 - d).toNat ≠ 0 := by omega
        have hfun : (fun τ => A τ d q.1 q.2) = fun _ => (0 : ℂ) := by
          funext τ; simp only [A, f1OfDrop, f1DropQ0, hd, hne, ↓reduceIte]
        rw [hfun]
        simp only [f1OfDrop, f1DropQ0, hd, hne, ↓reduceIte]
        exact hasDerivAt_const s (0 : ℂ))
    1 trivial
  intro d q hq
  have h1 := hSpec.2 f1ConicSector f1ConicSector 0 (f1ZCoordY i)
    flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
    flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
    (fun _ hw => hw)
    (h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 i) d q hq
  exact h1.trans ((hA_eq d q hq).symm.trans (by simp [A, hg_eq, hFlow1]))



/-- Proof of Appendix H.4 Block B2c2 (`T_h_4b2c2_flat_straight_spec_v1`). -/
theorem S_h_4b2c2_flat_straight_spec_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    T_h_4b2c2_flat_straight_spec_v1 :=
  ⟨flatStraightOp,
   fun x σ => (flatStraightOp_spec hA hF4 hF6 x σ).1,
   fun x σ => (flatStraightOp_spec hA hF4 hF6 x σ).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
