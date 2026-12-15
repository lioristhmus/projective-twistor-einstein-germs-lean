module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_canonical_h2_formal_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Topology BigOperators

private lemma h2_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1
  · intro q hq c hc
    have h1 := (hP.2.2.2.1 r).2 q hq c hc
    have h2 := (hQ.2.2.2.1 r).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 h2
    simp only [f1Piece, f1ToDrop, f1ZAdd]
    rw [h1, h2, mul_add]
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨MP + MQ, max AP AQ, add_nonneg hMP hMQ, lt_of_lt_of_le hAP (le_max_left _ _),
      fun r q hq => ?_⟩
    have h1 : ‖P (m - r) q.1 q.2‖ ≤ MP * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGP r q hq) ?_; gcongr; exact le_max_left _ _
    have h2 : ‖Q (m - r) q.1 q.2‖ ≤ MQ * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGQ r q hq) ?_; gcongr; exact le_max_right _ _
    calc
      ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        = ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖ := rfl
      _ ≤ ‖P (m - r) q.1 q.2‖ + ‖Q (m - r) q.1 q.2‖ := norm_add_le _ _
      _ ≤ (MP + MQ) * (max AP AQ) ^ r * (r.factorial : ℝ) := by linarith

private lemma h2_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (c : ℂ)
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (analyticOnNhd_const (v := c)).mul (hP.2.2.2.1 r).1
  · intro q hq lam hlam
    have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
    simp only [f1Piece, f1ToDrop] at h1
    simp only [f1Piece, f1ToDrop, f1ZSmul]
    rw [h1]; ring
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * MP, AP, mul_nonneg (norm_nonneg c) hMP, hAP, fun r q hq => ?_⟩
    simp only [f1ToDrop, f1ZSmul, norm_mul]
    calc
      ‖c‖ * ‖P (m - r) q.1 q.2‖ ≤ ‖c‖ * (MP * AP ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hGP r q hq) (norm_nonneg c)
      _ = ‖c‖ * MP * AP ^ r * (r.factorial : ℝ) := by ring

private lemma h2_f1ZIsAnalytic_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZSub P Q) := by
  have h : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [h]; exact h2_f1ZIsAnalytic_add hP (h2_f1ZIsAnalytic_smul (-1) hQ)
private lemma h2_f1ZIsAnalytic_drop_one {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hF : f1InFiltration (m - 1) U P) :
    f1ZIsAnalytic (m - 1) U P := by
  refine ⟨hF, hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have hpeq : f1Piece (f1ToDrop (m - 1) P) r = f1Piece (f1ToDrop m P) (r + 1) := by
      funext q; simp only [f1Piece, f1ToDrop, hsub]
    rw [hpeq]; exact (hP.2.2.2.1 (r + 1)).1
  · intro q hq c hc
    have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have h1 := (hP.2.2.2.1 (r + 1)).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 ⊢
    rw [hsub]; exact h1
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
    have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have h1 := hG (r + 1) q hq
    simp only [f1ToDrop] at h1 ⊢
    rw [hsub]
    have hpow2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := fun n => by
        induction n with
        | zero => norm_num
        | succ k ih =>
          have h1le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
          linarith
      exact_mod_cast hnat r
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    calc
      ‖P (m - ((r + 1 : ℕ) : ℤ)) q.1 q.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by rw [hfac]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by gcongr
      _ = (2 * M * A) * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [mul_pow, pow_succ A, pow_succ (2 : ℝ)]; ring


private theorem analyticLowerByNat
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (n : ℕ)
    (hP : f1ZIsAnalytic m U P)
    (hF : f1InFiltration (m - (n : ℤ)) U P) :
    f1ZIsAnalytic (m - (n : ℤ)) U P := by
  induction n generalizing m with
  | zero => simpa using hP
  | succ n ih =>
      have hNext : f1ZIsAnalytic (m - 1) U P :=
        h2_f1ZIsAnalytic_drop_one hP
          (fun e he q hq => hF e (by omega) q hq)
      have hsub : (m - 1) - (n : ℤ) = m - ((n + 1 : ℕ) : ℤ) := by omega
      rw [← hsub] at hF ⊢
      exact ih hNext hF

/-- For the very same chosen analytic H.2 local map, degree d of
its output on analytic inputs depends only on degrees ≥d. -/
private theorem exactH2FiniteDegreeOnAnalytic
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E)
    {m d : ℤ} {P R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hR : f1ZIsAnalytic m U R)
    (hEq : ∀ e : ℤ, d ≤ e → ∀ q ∈ U, P e q.1 q.2 = R e q.1 q.2) :
    ∀ q ∈ V, k P d q.1 q.2 = k R d q.1 q.2 := by
  intro q hq
  by_cases hmd : m < d
  · exact ((hk.2.2.2.2.1 m P hP).1.1 d hmd q hq).trans
      (((hk.2.2.2.2.1 m R hR).1.1 d hmd q hq).symm)
  have hsub : f1ZIsAnalytic m U (f1ZSub P R) := h2_f1ZIsAnalytic_sub hP hR
  have hn : m - (((m - (d - 1)).toNat : ℕ) : ℤ) = d - 1 := by omega
  have hF : f1InFiltration (d - 1) U (f1ZSub P R) :=
    fun e he u hu => sub_eq_zero.mpr (hEq e (by omega) u hu)
  have hLow := analyticLowerByNat (m - (d - 1)).toNat hsub (by rw [hn]; exact hF)
  rw [hn] at hLow
  have hZero := (hk.2.2.2.2.1 (d - 1) (f1ZSub P R) hLow).1.1 d (by omega) q hq
  have hExpr : f1ZSub P R = f1ZAdd P (f1ZSmul (-1) R) := by
    funext e y p
    simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [hExpr] at hZero
  have hAdd := hk.2.2.1 P (f1ZSmul (-1) R) d q hq
  have hSmul := hk.2.2.2.1 (-1) R d q hq
  change k (f1ZAdd P (f1ZSmul (-1) R)) d q.1 q.2 =
    k P d q.1 q.2 + k (f1ZSmul (-1) R) d q.1 q.2 at hAdd
  change k (f1ZSmul (-1) R) d q.1 q.2 = (-1 : ℂ) * k R d q.1 q.2 at hSmul
  rw [hZero,hSmul,neg_one_mul,← sub_eq_add_neg] at hAdd
  exact sub_eq_zero.mp hAdd.symm


/-- Finite truncations are genuinely Gevrey on the same source; use
a finite positive sum of compact bounds, not growth of the input. -/
private theorem h2FiniteDegreeCutIsAnalytic {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) :
    f1ZIsAnalytic m U (h4CanonicalH2DegreeCutV1 d P) := by
  classical
  refine ⟨?_,hP.1,hP.2.1,?_,?_⟩
  · intro e he q hq
    simp [h4CanonicalH2DegreeCutV1,hP.2.2.1 e he q hq]
  · intro r
    by_cases hKeep : d ≤ m - (r : ℤ)
    · have hPiece : f1Piece (f1ToDrop m (h4CanonicalH2DegreeCutV1 d P)) r =
          f1ZPiece P (m - (r : ℤ)) := by
        funext q
        change (if d ≤ m - (r : ℤ) then P (m - (r : ℤ)) q.1 q.2 else 0) =
          P (m - (r : ℤ)) q.1 q.2
        simp [hKeep]
      rw [hPiece]
      exact hP.2.2.2 r
    · have hzero : f1Piece (f1ToDrop m (h4CanonicalH2DegreeCutV1 d P)) r = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece,f1ToDrop,h4CanonicalH2DegreeCutV1,hKeep]
      rw [hzero]
      exact ⟨analyticOnNhd_const, fun q hq c hc => by simp⟩
  · intro K hK hKU
    have hb : ∀ r : ℕ, ∃ M : ℝ, ∀ q ∈ K, ‖P (m - (r : ℤ)) q.1 q.2‖ ≤ M := by
      intro r
      exact hK.exists_bound_of_continuousOn
        ((hP.2.2.2 r).1.continuousOn.mono hKU)
    choose M hM using hb
    let J := Finset.range ((m-d).toNat + 1)
    let B := ∑ r ∈ J, max (M r) 0
    have hB : 0 ≤ B := Finset.sum_nonneg fun r _ => le_max_right _ _
    refine ⟨B,1,hB,zero_lt_one,?_⟩
    intro r q hq
    rw [one_pow,mul_one]
    by_cases hKeep : d ≤ m - (r : ℤ)
    · have hr : r ∈ J := Finset.mem_range.mpr (by omega)
      have hrB : max (M r) 0 ≤ B :=
        Finset.single_le_sum (fun a _ => le_max_right (M a) (0 : ℝ)) hr
      have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast (show 1 ≤ r.factorial from Nat.factorial_pos r)
      have hgrow : B ≤ B * (r.factorial : ℝ) := by
        nlinarith
      simpa only [f1ToDrop,h4CanonicalH2DegreeCutV1,ite_eq_left hKeep] using
        (((hM r q hq).trans (le_max_left (M r) 0)).trans hrB).trans hgrow
    · simp only [f1ToDrop,h4CanonicalH2DegreeCutV1,ite_eq_right hKeep,norm_zero]
      positivity

private theorem analyticInputIsFormal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1,hP.2.2.1,hP.1,hP.2.2.2.1⟩

private theorem exactH2FormalLiftAgreesOnAnalytic
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn V (h4CanonicalH2FormalLiftV1 k P) (k P) := by
  intro d q hq
  apply exactH2FiniteDegreeOnAnalytic hk
    (h2FiniteDegreeCutIsAnalytic (analyticInputIsFormal hP) d) hP _ q hq
  intro e he x hx
  simp only [h4CanonicalH2DegreeCutV1,ite_eq_left he]

private theorem exactH2FormalLiftFormalAndPrincipal
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E)
    (hVopen : IsOpen V) (hVconic : f1IsConic V)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m V (h4CanonicalH2FormalLiftV1 k P) ∧
      ∀ q ∈ V, f1Principal m (h4CanonicalH2FormalLiftV1 k P) q =
        E (f1Principal m (h4CanonicalH2DegreeCutV1 m P)) q := by
  have hcut (d : ℤ) := (hk.2.2.2.2.1 m _ (h2FiniteDegreeCutIsAnalytic hP d))
  refine ⟨⟨hVopen,hVconic,?_,?_⟩,?_⟩
  · intro d hd q hq
    exact (hcut d).1.1 d hd q hq
  · intro r
    exact (analyticInputIsFormal (hcut (m - (r : ℤ))).1).2.2.2 r
  · exact (hcut m).2

private theorem exactH2FormalLiftLocal
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E) {P R : F1ZSym}
    (hEq : f1ZEqOn U P R) :
    f1ZEqOn V (h4CanonicalH2FormalLiftV1 k P) (h4CanonicalH2FormalLiftV1 k R) := by
  intro d q hq
  apply hk.1 _ _ _ d q hq
  intro e y hy
  by_cases he : d ≤ e <;> simp [h4CanonicalH2DegreeCutV1,he,hEq e y hy]

theorem S_h_4c2d_canonical_h2_formal_lift_v1_v1 : T_h_4c2d_canonical_h2_formal_lift_v1 :=
  ⟨@exactH2FiniteDegreeOnAnalytic,
    @h2FiniteDegreeCutIsAnalytic,
    @exactH2FormalLiftAgreesOnAnalytic,
    @exactH2FormalLiftFormalAndPrincipal,
    @exactH2FormalLiftLocal⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
