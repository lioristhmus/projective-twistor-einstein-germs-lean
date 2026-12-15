module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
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
theorem h2FiniteDegreeCutIsAnalytic {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) :
    f1ZIsAnalytic m U (h4StructuredH2WordDegreeCutV1 d P) := by
  classical
  refine ⟨?_,hP.1,hP.2.1,?_,?_⟩
  · intro e he q hq
    simp [h4StructuredH2WordDegreeCutV1,hP.2.2.1 e he q hq]
  · intro r
    by_cases hKeep : d ≤ m - (r : ℤ)
    · have hPiece : f1Piece (f1ToDrop m (h4StructuredH2WordDegreeCutV1 d P)) r =
          f1ZPiece P (m - (r : ℤ)) := by
        funext q
        change (if d ≤ m - (r : ℤ) then P (m - (r : ℤ)) q.1 q.2 else 0) =
          P (m - (r : ℤ)) q.1 q.2
        simp [hKeep]
      rw [hPiece]
      exact hP.2.2.2 r
    · have hzero : f1Piece (f1ToDrop m (h4StructuredH2WordDegreeCutV1 d P)) r = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece,f1ToDrop,h4StructuredH2WordDegreeCutV1,hKeep]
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
      simpa only [f1ToDrop,h4StructuredH2WordDegreeCutV1,ite_eq_left hKeep] using
        (((hM r q hq).trans (le_max_left (M r) 0)).trans hrB).trans hgrow
    · simp only [f1ToDrop,h4StructuredH2WordDegreeCutV1,ite_eq_right hKeep,norm_zero]
      positivity

private theorem analyticInputIsFormal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1,hP.2.2.1,hP.1,hP.2.2.2.1⟩

private theorem exactH2FormalLiftAgreesOnAnalytic
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn V (h4StructuredH2WordLiftV1 k P) (k P) := by
  intro d q hq
  apply exactH2FiniteDegreeOnAnalytic hk
    (h2FiniteDegreeCutIsAnalytic (analyticInputIsFormal hP) d) hP _ q hq
  intro e he x hx
  simp only [h4StructuredH2WordDegreeCutV1,ite_eq_left he]

private theorem exactH2FormalLiftFormalAndPrincipal
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E)
    (hVopen : IsOpen V) (hVconic : f1IsConic V)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m V (h4StructuredH2WordLiftV1 k P) ∧
      ∀ q ∈ V, f1Principal m (h4StructuredH2WordLiftV1 k P) q =
        E (f1Principal m (h4StructuredH2WordDegreeCutV1 m P)) q := by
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
    f1ZEqOn V (h4StructuredH2WordLiftV1 k P) (h4StructuredH2WordLiftV1 k R) := by
  intro d q hq
  apply hk.1 _ _ _ d q hq
  intro e y hy
  by_cases he : d ≤ e <;> simp [h4StructuredH2WordDegreeCutV1,he,hEq e y hy]

private lemma h2_f1DY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DY, Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]

private lemma h2_f1DP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DP, Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]

private lemma h2_iter_congr {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hD : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U) :
    ∀ (n : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U → Set.EqOn (D^[n] u) (D^[n] v) U
  | 0, _, _, huv => huv
  | n + 1, u, v, huv => h2_iter_congr hD n (D u) (D v) (hD u v huv)

private lemma h2_f1IterY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U :=
  h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _
    (h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _
      (h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 0 h) (α 0) u v huv))

private lemma h2_f1IterP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U :=
  h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 2 h) (α 2) _ _
    (h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 1 h) (α 1) _ _
      (h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 0 h) (α 0) u v huv))


/-- The exact degree-d product sees only the two indicated tails above
its thresholds. Equality on the SAME open gives derivative congruence. -/
private theorem formalZProdFiniteThreshold
    {U : Set F1PhasePt} (hOpen : IsOpen U) {m n d : ℤ}
    {P P' Q Q' : F1ZSym}
    (hP : ∀ e : ℤ, d - n ≤ e → ∀ q ∈ U, P e q.1 q.2 = P' e q.1 q.2)
    (hQ : ∀ e : ℤ, d - m ≤ e → ∀ q ∈ U, Q e q.1 q.2 = Q' e q.1 q.2) :
    ∀ q ∈ U, f1ZProd m n P Q d q.1 q.2 = f1ZProd m n P' Q' d q.1 q.2 := by
  intro q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r hr => ?_
    refine Finset.sum_congr rfl fun s hs => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0,a1,(m + n - d).toNat - r - s - a0 - a1]
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    have hPE : EqOn (f1Piece (f1ToDrop m P) r) (f1Piece (f1ToDrop m P') r) U :=
      fun w hw => hP (m - (r : ℤ)) (by omega) w hw
    have hQE : EqOn (f1Piece (f1ToDrop n Q) s) (f1Piece (f1ToDrop n Q') s) U :=
      fun w hw => hQ (n - (s : ℤ)) (by omega) w hw
    rw [h2_f1IterP_congr hOpen α hPE hq, h2_f1IterY_congr hOpen α hQE hq]
  · rfl

/-- The degree-d complex-linear adjoint only sees degrees at least d
on the same conic open, including its literal negative momenta. -/
private theorem formalZAdjointFiniteThreshold
    {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    {m d : ℤ} {P R : F1ZSym}
    (hP : ∀ e : ℤ, d ≤ e → ∀ q ∈ U, P e q.1 q.2 = R e q.1 q.2) :
    ∀ q ∈ U, f1ZAdjoint m P d q.1 q.2 = f1ZAdjoint m R d q.1 q.2 := by
  intro q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r hr => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0,a1,(m - d).toNat - r - a0 - a1]
    have hr' := Finset.mem_range.mp hr
    have hEq : EqOn (f1NegMom (f1Piece (f1ToDrop m P) r))
        (f1NegMom (f1Piece (f1ToDrop m R) r)) U := fun w hw => by
      have hwneg : (w.1, -w.2) ∈ U := by
        have := hConic w hw (-1) (by norm_num)
        simpa using this
      exact hP (m - (r : ℤ)) (by omega) (w.1,-w.2) hwneg
    rw [h2_f1IterP_congr hOpen α (h2_f1IterY_congr hOpen α hEq) hq]
  · rfl

private lemma h2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [f1ToDrop, f1OfDrop, hle, hnat, ↓reduceIte]

private lemma h2_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hd := (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2
  refine ⟨fun d hd' q _ => by
      have hnot : ¬ d ≤ m + n := not_le.mpr hd'
      simp [f1ZProd, f1OfDrop, hnot],
    hd.1, hd.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · simp only [f1ZProd, h2_f1ToDrop_ofDrop]
    exact hd.2.2.1 r
  · simp only [f1ZProd, h2_f1ToDrop_ofDrop]
    exact hd.2.2.2 K hK hKU

private lemma h2_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hd := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1
  refine ⟨fun d hd' q _ => by
      have hnot : ¬ d ≤ m := not_le.mpr hd'
      simp [f1ZAdjoint, f1OfDrop, hnot],
    hd.1, hd.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · simp only [f1ZAdjoint, h2_f1ToDrop_ofDrop]
    exact hd.2.2.1 r
  · simp only [f1ZAdjoint, h2_f1ToDrop_ofDrop]
    exact hd.2.2.2 K hK hKU
private theorem cutEqOn {U : Set F1PhasePt} {P R : F1ZSym} {d : ℤ}
    (h : ∀ e : ℤ, d ≤ e → ∀ q ∈ U, P e q.1 q.2 = R e q.1 q.2) :
    f1ZEqOn U (h4StructuredH2WordDegreeCutV1 d P) (h4StructuredH2WordDegreeCutV1 d R) := by
  intro e q hq
  by_cases he : d ≤ e
  · simpa only [h4StructuredH2WordDegreeCutV1,ite_eq_left he] using h e he q hq
  · simp only [h4StructuredH2WordDegreeCutV1,ite_eq_right he]

private theorem liftTailEq
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E)
    {m b : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    ∀ e : ℤ, b ≤ e → ∀ q ∈ V,
      h4StructuredH2WordLiftV1 k P e q.1 q.2 = k (h4StructuredH2WordDegreeCutV1 b P) e q.1 q.2 := by
  intro e he q hq
  apply exactH2FiniteDegreeOnAnalytic hk
    (h2FiniteDegreeCutIsAnalytic hP e) (h2FiniteDegreeCutIsAnalytic hP b) _ q hq
  intro j hj w hw
  simp only [h4StructuredH2WordDegreeCutV1,ite_eq_left hj,ite_eq_left (he.trans hj)]

/-- The SAME analytic H2 operator's canonical coefficient lift preserves
multiplication on all formal inputs on the original open source/target. -/
private theorem exactH2FormalLiftProduct
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E) (hVo : IsOpen V)
    {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZEqOn V (h4StructuredH2WordLiftV1 k (f1ZProd m n P Q))
      (f1ZProd m n (h4StructuredH2WordLiftV1 k P) (h4StructuredH2WordLiftV1 k Q)) := by
  intro d q hq
  let Pe := h4StructuredH2WordDegreeCutV1 (d-n) P
  let Qe := h4StructuredH2WordDegreeCutV1 (d-m) Q
  let R := f1ZProd m n Pe Qe
  have hPa : f1ZIsAnalytic m U Pe := h2FiniteDegreeCutIsAnalytic hP _
  have hQa : f1ZIsAnalytic n U Qe := h2FiniteDegreeCutIsAnalytic hQ _
  have hRa : f1ZIsAnalytic (m+n) U R :=
    h2_f1ZProd_analytic hF1 hPa hQa
  have hTail : ∀ e : ℤ, d ≤ e → ∀ u ∈ U,
      f1ZProd m n P Q e u.1 u.2 = R e u.1 u.2 := by
    intro e he
    apply formalZProdFiniteThreshold hP.1
    · intro j hj u hu
      simp only [Pe,h4StructuredH2WordDegreeCutV1,ite_eq_left (show d-n ≤ j by omega)]
    · intro j hj u hu
      simp only [Qe,h4StructuredH2WordDegreeCutV1,ite_eq_left (show d-m ≤ j by omega)]
  calc
    _ = h4StructuredH2WordLiftV1 k R d q.1 q.2 := hk.1 _ _ (cutEqOn hTail) d q hq
    _ = k R d q.1 q.2 := exactH2FormalLiftAgreesOnAnalytic hk hRa d q hq
    _ = f1ZProd m n (k Pe) (k Qe) d q.1 q.2 :=
      hk.2.2.2.2.2.1 m n Pe Qe hPa hQa d q hq
    _ = _ := (formalZProdFiniteThreshold hVo (liftTailEq hk hP) (liftTailEq hk hQ) q hq).symm

/-- Formal adjoint on the same actual conic windows. -/
private theorem exactH2FormalLiftAdjoint
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E) (hVo : IsOpen V) (hVc : f1IsConic V)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn V (h4StructuredH2WordLiftV1 k (f1ZAdjoint m P))
      (f1ZAdjoint m (h4StructuredH2WordLiftV1 k P)) := by
  intro d q hq
  let Pe := h4StructuredH2WordDegreeCutV1 d P
  let R := f1ZAdjoint m Pe
  have hPa : f1ZIsAnalytic m U Pe := h2FiniteDegreeCutIsAnalytic hP _
  have hRa : f1ZIsAnalytic m U R :=
    h2_f1ZAdjoint_analytic hF1 hPa
  have hTail : ∀ e : ℤ, d ≤ e → ∀ u ∈ U,
      f1ZAdjoint m P e u.1 u.2 = R e u.1 u.2 := by
    intro e he
    apply formalZAdjointFiniteThreshold hP.1 hP.2.1
    intro j hj u hu
    simp only [Pe,h4StructuredH2WordDegreeCutV1,ite_eq_left (he.trans hj)]
  calc
    _ = h4StructuredH2WordLiftV1 k R d q.1 q.2 := hk.1 _ _ (cutEqOn hTail) d q hq
    _ = k R d q.1 q.2 := exactH2FormalLiftAgreesOnAnalytic hk hRa d q hq
    _ = f1ZAdjoint m (k Pe) d q.1 q.2 :=
      hk.2.2.2.2.2.2 m Pe hPa d q hq
    _ = _ := (formalZAdjointFiniteThreshold hVo hVc (liftTailEq hk hP) q hq).symm

private theorem liftFormalPrincipalPullback
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    (Φ : F1PhasePt → F1PhasePt)
    (hk : f1IsLocalOpMap U V k (fun f q => f (Φ q)))
    (hVo : IsOpen V) (hVc : f1IsConic V) {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m V (h4StructuredH2WordLiftV1 k P) ∧
      ∀ q ∈ V, f1Principal m (h4StructuredH2WordLiftV1 k P) q =
        f1Principal m P (Φ q) := by
  obtain ⟨hA,hS⟩ := exactH2FormalLiftFormalAndPrincipal hk hVo hVc hP
  refine ⟨hA,fun q hq => ?_⟩
  simpa only [f1Principal,h4StructuredH2WordDegreeCutV1,ite_eq_left (le_refl m)] using hS q hq

/-- Every associated grade of the literal formal-lifted word is fixed.
The classical phase words of the original orientations are unchanged. -/
private theorem tripleExactH2FormalLiftGradedIdentity
    (U V W : Set F1PhasePt) (a b c : F1ZSym → F1ZSym)
    (A B C : F1PhasePt → F1PhasePt)
    (hUo : IsOpen U) (hUc : f1IsConic U)
    (hVo : IsOpen V) (hVc : f1IsConic V)
    (hWo : IsOpen W) (hWc : f1IsConic W)
    (ha : f1IsLocalOpMap U V a (fun f q => f (A q)))
    (hb : f1IsLocalOpMap V W b (fun f q => f (B q)))
    (hc : f1IsLocalOpMap W U c (fun f q => f (C q)))
    (hC : MapsTo C U W) (hB : MapsTo B W V)
    (hLoop : ∀ q ∈ U, A (B (C q)) = q)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    let word := h4StructuredH2WordLiftV1 c (h4StructuredH2WordLiftV1 b (h4StructuredH2WordLiftV1 a P))
    f1ZIsFormalAnalytic m U word ∧
      ∀ q ∈ U, f1Principal m word q = f1Principal m P q := by
  intro word
  have h₁ := liftFormalPrincipalPullback A ha hVo hVc hP
  have h₂ := liftFormalPrincipalPullback B hb hWo hWc h₁.1
  have h₃ := liftFormalPrincipalPullback C hc hUo hUc h₂.1
  refine ⟨h₃.1,fun q hq => ?_⟩
  exact (h₃.2 q hq).trans ((h₂.2 (C q) (hC hq)).trans
    ((h₁.2 (B (C q)) (hB (hC hq))).trans
      (congrArg (f1Principal m P) (hLoop q hq))))

private lemma h2_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZOne, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K _ _ => ?_⟩
  · have hpiece : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    rw [hpiece]; exact analyticOnNhd_const
  · intro q _ c _
    by_cases hr : r = 0
    · subst hr; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]


private theorem liftUnit
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E) (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZEqOn V (h4StructuredH2WordLiftV1 k f1ZOne) f1ZOne :=
  fun d q hq => (exactH2FormalLiftAgreesOnAnalytic hk
    (h2_f1ZIsAnalytic_one hUo hUc) d q hq).trans (hk.2.1 d q hq)

private theorem liftAdd
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E) (P Q : F1ZSym) :
    f1ZEqOn V (h4StructuredH2WordLiftV1 k (f1ZAdd P Q))
      (f1ZAdd (h4StructuredH2WordLiftV1 k P) (h4StructuredH2WordLiftV1 k Q)) := by
  intro d q hq
  have hcut : h4StructuredH2WordDegreeCutV1 d (f1ZAdd P Q) =
      f1ZAdd (h4StructuredH2WordDegreeCutV1 d P) (h4StructuredH2WordDegreeCutV1 d Q) := by
    funext e y p
    by_cases he : d ≤ e <;> simp [h4StructuredH2WordDegreeCutV1,f1ZAdd,he]
  change k (h4StructuredH2WordDegreeCutV1 d (f1ZAdd P Q)) d q.1 q.2 = _
  rw [hcut]
  exact hk.2.2.1 _ _ d q hq

private theorem liftSmul
    {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
    {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hk : f1IsLocalOpMap U V k E) (r : ℂ) (P : F1ZSym) :
    f1ZEqOn V (h4StructuredH2WordLiftV1 k (f1ZSmul r P))
      (f1ZSmul r (h4StructuredH2WordLiftV1 k P)) := by
  intro d q hq
  have hcut : h4StructuredH2WordDegreeCutV1 d (f1ZSmul r P) =
      f1ZSmul r (h4StructuredH2WordDegreeCutV1 d P) := by
    funext e y p
    by_cases he : d ≤ e <;> simp [h4StructuredH2WordDegreeCutV1,f1ZSmul,he]
  change k (h4StructuredH2WordDegreeCutV1 d (f1ZSmul r P)) d q.1 q.2 = _
  rw [hcut]
  exact hk.2.2.2.1 r _ d q hq

private theorem symbolEqTrans
    {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hP : f1ZEqOn U P Q) (hQ : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (hP d q hq).trans (hQ d q hq)

/-- Exact complete formal F.8 fiber predicate for the word of three
fixed analytic arrows, lifted coefficientwise without changing their
analytic actions. Requires the true classical loop on the same tests. -/
private theorem tripleExactH2FormalLiftStructured
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (U V W : Set F1PhasePt) (a b c : F1ZSym → F1ZSym)
    (A B C : F1PhasePt → F1PhasePt)
    (hUo : IsOpen U) (hUc : f1IsConic U)
    (hVo : IsOpen V) (hVc : f1IsConic V)
    (hWo : IsOpen W) (hWc : f1IsConic W)
    (ha : f1IsLocalOpMap U V a (fun f q => f (A q)))
    (hb : f1IsLocalOpMap V W b (fun f q => f (B q)))
    (hc : f1IsLocalOpMap W U c (fun f q => f (C q)))
    (hC : MapsTo C U W) (hB : MapsTo B W V)
    (hLoop : ∀ q ∈ U, A (B (C q)) = q) :
    f1IsStructuredLocalAuto U (fun P =>
      h4StructuredH2WordLiftV1 c (h4StructuredH2WordLiftV1 b (h4StructuredH2WordLiftV1 a P))) := by
  refine ⟨hUo,hUc,?_,?_,?_,?_,?_,?_,?_⟩
  · intro P Q hPQ
    exact exactH2FormalLiftLocal hc (exactH2FormalLiftLocal hb (exactH2FormalLiftLocal ha hPQ))
  · exact symbolEqTrans
      (exactH2FormalLiftLocal hc (exactH2FormalLiftLocal hb (liftUnit ha hUo hUc)))
      (symbolEqTrans (exactH2FormalLiftLocal hc (liftUnit hb hVo hVc)) (liftUnit hc hWo hWc))
  · intro P Q
    exact symbolEqTrans
      (exactH2FormalLiftLocal hc (exactH2FormalLiftLocal hb (liftAdd ha P Q)))
      (symbolEqTrans (exactH2FormalLiftLocal hc (liftAdd hb _ _)) (liftAdd hc _ _))
  · intro r P
    exact symbolEqTrans
      (exactH2FormalLiftLocal hc (exactH2FormalLiftLocal hb (liftSmul ha r P)))
      (symbolEqTrans (exactH2FormalLiftLocal hc (liftSmul hb r _)) (liftSmul hc r _))
  · intro m P hP
    exact tripleExactH2FormalLiftGradedIdentity U V W a b c A B C hUo hUc hVo hVc
      hWo hWc ha hb hc hC hB hLoop hP
  · intro m n P Q hP hQ
    have hPa := (liftFormalPrincipalPullback A ha hVo hVc hP).1
    have hQa := (liftFormalPrincipalPullback A ha hVo hVc hQ).1
    have hPb := (liftFormalPrincipalPullback B hb hWo hWc hPa).1
    have hQb := (liftFormalPrincipalPullback B hb hWo hWc hQa).1
    exact symbolEqTrans
      (exactH2FormalLiftLocal hc (exactH2FormalLiftLocal hb (exactH2FormalLiftProduct hF1 ha hVo hP hQ)))
      (symbolEqTrans (exactH2FormalLiftLocal hc (exactH2FormalLiftProduct hF1 hb hWo hPa hQa))
        (exactH2FormalLiftProduct hF1 hc hUo hPb hQb))
  · intro m P hP
    have hPa := (liftFormalPrincipalPullback A ha hVo hVc hP).1
    have hPb := (liftFormalPrincipalPullback B hb hWo hWc hPa).1
    exact symbolEqTrans
      (exactH2FormalLiftLocal hc (exactH2FormalLiftLocal hb (exactH2FormalLiftAdjoint hF1 ha hVo hVc hP)))
      (symbolEqTrans (exactH2FormalLiftLocal hc (exactH2FormalLiftAdjoint hF1 hb hWo hWc hPa))
        (exactH2FormalLiftAdjoint hF1 hc hUo hUc hPb))

theorem S_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1_v1 (hF1 : T_f_1_local_model_and_finite_descent_v1) : T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1 := by
  intro U V W a b c A B C hUo hUc hVo hVc hWo hWc ha hb hc hC hB hLoop
  exact tripleExactH2FormalLiftStructured hF1 U V W a b c A B C hUo hUc hVo hVc hWo hWc
    ha hb hc hC hB hLoop

end ProjectiveTwistorEinsteinGerms.Cards
end
