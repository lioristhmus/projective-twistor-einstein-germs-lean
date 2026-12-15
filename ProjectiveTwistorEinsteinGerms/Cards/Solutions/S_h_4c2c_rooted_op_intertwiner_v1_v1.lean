module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_op_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1

/-!
# Solution: Appendix H.4 Block C2c Framing-Independent Operator Intertwiner, Overlap Descent,
Exact Counit Uniqueness, and Equivalence Relation (`S_h_4c2c_rooted_op_intertwiner_v1_v1`)

Proves `T_h_4c2c_rooted_op_intertwiner_v1` directly from `T_f_1_local_model_and_finite_descent_v1`
and `T_h_4c2a_local_quant_and_unitary_v1` with ZERO `h4HasOrder0SymbolLaw` and ZERO raw `opModGen0`
framing assumptions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Lightweight `f1Z`, Contact-Symplectic, and Atlas Helpers -/

private lemma h4oi_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4oi_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4oi_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma h4oi_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4oi_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private lemma h4oi_f1ZIsAnalytic_mono {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hsub)⟩

private lemma h4oi_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  simp [f1ToDrop, f1OfDrop, hle]

private lemma h4oi_f1ZIsAnalytic_one {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun k hk _ _ => by
      have hn : ¬ k ≤ 0 := not_le.mpr hk
      simp [f1ZOne, f1OfDrop, hn],
    hUo, hUc, fun r => ⟨by
      by_cases hr : r = 0
      · subst hr; exact analyticOnNhd_const
      · have hz : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => 0 := by
          funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
        rw [hz]; exact analyticOnNhd_const,
      fun q _ c _ => by
        by_cases hr : r = 0
        · subst hr; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        · simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩,
    fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => by
      by_cases hr : r = 0
      · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩⟩

private lemma h4oi_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hsub : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), fun q hq => hP.2 q (hsub hq)⟩

private lemma h4oi_f1FirstUnitClass_localOp {D_src D_tgt : Set F1PhasePt}
    {psi : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hpsi : f1IsLocalOpMap D_src D_tgt psi (fun f q => f (Φ q)))
    (hmaps : Set.MapsTo Φ D_tgt D_src) {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 D_src P) (hU1 : f1FirstUnitClass D_src P) :
    f1FirstUnitClass D_tgt (psi P) := by
  have hpsiP := hpsi.2.2.2.2.1 0 P hP
  refine ⟨hpsiP.1.1, fun q hq => ?_⟩
  change f1Principal 0 (psi P) q = 1
  rw [hpsiP.2 q hq]
  exact hU1.2 (Φ q) (hmaps hq)

private lemma h4oi_f1FirstUnitClass_prod {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ 0 := by omega
      simp [f1ZProd, f1OfDrop, hnot], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1Piece, f1ToDrop, hP.2 q hq, hQ.2 q hq]

private lemma h4oi_f1FirstUnitClass_adj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym}
    (hPa : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], fun q hq => ?_⟩
  have h := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hPa.2 hPa.2).2.2.2.2.1 q hq
  simpa [f1ZAdjoint, f1OfDrop, f1ToDrop, hP1.2 q hq] using h

private lemma h4oi_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ m + n := not_le.mpr hd
      simp [f1ZProd, f1OfDrop, hnot], ?_⟩
  rw [f1ZProd, h4oi_f1ToDrop_ofDrop]
  exact (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2

private lemma h4oi_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  have h1 := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  simp only [f1ZProd, h4oi_f1ToDrop_ofDrop, f1OfDrop]
  have hadd : m + n + l = m + (n + l) := add_assoc m n l
  rw [hadd]
  split_ifs with hd
  · exact h1 (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4oi_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).1
  simp only [f1ZProd, f1ZOne, h4oi_f1ToDrop_ofDrop, f1OfDrop, zero_add]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4oi_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).2.1
  simp only [f1ZProd, f1ZOne, h4oi_f1ToDrop_ofDrop, f1OfDrop, add_zero]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4oi_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ m := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], ?_⟩
  rw [f1ZAdjoint, h4oi_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4oi_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  have h1 := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.1
  simp only [f1ZAdjoint, h4oi_f1ToDrop_ofDrop, f1OfDrop]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4oi_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  have h1 := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  simp only [f1ZAdjoint, f1ZProd, h4oi_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact h1 (m + n - d).toNat q hq
  · rfl

private lemma h4oi_f1ZAdjoint_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  have h1a := h4oi_f1ZIsAnalytic_one hUo hUc
  intro d q hq
  have h := (hF1.2.2.1 U 0 0 (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne) h1a.2 h1a.2).2.1
  simp only [f1ZAdjoint, f1ZOne, h4oi_f1ToDrop_ofDrop, f1OfDrop]
  split_ifs with hd
  · exact h (0 - d).toNat q hq
  · rfl

private lemma h4oi_f1DY_congr_open {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (h : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, h⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4oi_f1DP_congr_open {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (h : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, h⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4oi_f1DY_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4oi_f1DY_iter_congr hUo i k (h4oi_f1DY_congr_open hUo hfg i) q hq

private lemma h4oi_f1DP_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4oi_f1DP_iter_congr hUo i k (h4oi_f1DP_congr_open hUo hfg i) q hq

private lemma h4oi_f1IterY_congr_open {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q :=
  h4oi_f1DY_iter_congr hUo 2 (α 2)
    (h4oi_f1DY_iter_congr hUo 1 (α 1)
      (h4oi_f1DY_iter_congr hUo 0 (α 0) hfg))

private lemma h4oi_f1IterP_congr_open {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q :=
  h4oi_f1DP_iter_congr hUo 2 (α 2)
    (h4oi_f1DP_iter_congr hUo 1 (α 1)
      (h4oi_f1DP_iter_congr hUo 0 (α 0) hfg))

private lemma h4oi_f1ZProd_congr {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hp := h4oi_f1IterP_congr_open hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hP (m - r) x hx) q hq
    have hq' := h4oi_f1IterY_congr_open hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hQ (n - s) x hx) q hq
    exact congrArg₂ (· * ·) (congrArg _ hp) hq'
  · rfl

private lemma h4oi_f1ZProd_unitary (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (hWo : IsOpen W)
    {A B : F1ZSym} (hAa : f1ZIsAnalytic 0 W A) (hBa : f1ZIsAnalytic 0 W B)
    (hAul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne)
    (hAur : f1ZEqOn W (f1ZProd 0 0 A (f1ZAdjoint 0 A)) f1ZOne)
    (hBul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne)
    (hBur : f1ZEqOn W (f1ZProd 0 0 B (f1ZAdjoint 0 B)) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne ∧
    f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) f1ZOne := by
  have hAaa := h4oi_f1ZAdjoint_analytic hF1 hAa
  have hBaa := h4oi_f1ZAdjoint_analytic hF1 hBa
  have hAB := h4oi_f1ZProd_analytic hF1 hAa hBa
  have hBaAa := h4oi_f1ZProd_analytic hF1 hBaa hAaa
  constructor
  · refine h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hWo 0 0
      (h4oi_f1ZAdjoint_prod hF1 hAa hBa) (h4oi_f1ZEqOn_refl _ _)) ?_
    refine h4oi_f1ZEqOn_trans (h4oi_f1ZProd_assoc hF1 hBaa hAaa hAB) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) B :=
      h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm (h4oi_f1ZProd_assoc hF1 hAaa hAa hBa))
        (h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hWo 0 0 hAul (h4oi_f1ZEqOn_refl _ _))
          (h4oi_f1ZProd_one_left hF1 hBa))
    exact h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hWo 0 0 (h4oi_f1ZEqOn_refl _ _) hmid) hBul
  · refine h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hWo 0 0 (h4oi_f1ZEqOn_refl _ _)
      (h4oi_f1ZAdjoint_prod hF1 hAa hBa)) ?_
    refine h4oi_f1ZEqOn_trans (h4oi_f1ZProd_assoc hF1 hAa hBa hBaAa) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) (f1ZAdjoint 0 A) :=
      h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm (h4oi_f1ZProd_assoc hF1 hBa hBaa hAaa))
        (h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hWo 0 0 hBur (h4oi_f1ZEqOn_refl _ _))
          (h4oi_f1ZProd_one_left hF1 hAaa))
    exact h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hWo 0 0 (h4oi_f1ZEqOn_refl _ _) hmid) hAur

private lemma h4oi_f1ZAd_comp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Vt : Set F1PhasePt} (hVto : IsOpen Vt) {m : ℤ} {X Y B : F1ZSym}
    (hXa : f1ZIsAnalytic 0 Vt X) (hYa : f1ZIsAnalytic 0 Vt Y) (hBa : f1ZIsAnalytic m Vt B) :
    f1ZEqOn Vt (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd m 0 (f1ZProd 0 m Y B) (f1ZAdjoint 0 Y))) (f1ZAdjoint 0 X)) := by
  have hXaa := h4oi_f1ZAdjoint_analytic hF1 hXa
  have hYaa := h4oi_f1ZAdjoint_analytic hF1 hYa
  have hYB := h4oi_f1ZProd_analytic hF1 hYa hBa
  have h1 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X))) := by
    have hass := h4oi_f1ZProd_assoc hF1 hXa hYa hBa
    rw [zero_add, zero_add] at hass
    exact h4oi_f1ZProd_congr hVto m 0 hass (h4oi_f1ZAdjoint_prod hF1 hXa hYa)
  have hXYB' : f1ZIsAnalytic m Vt (f1ZProd 0 m X (f1ZProd 0 m Y B)) := by
    have h := h4oi_f1ZProd_analytic hF1 hXa (by rwa [zero_add] at hYB)
    rwa [zero_add] at h
  have h2 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X)))
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZAdjoint 0 Y)) (f1ZAdjoint 0 X)) := by
    have h := h4oi_f1ZEqOn_symm (h4oi_f1ZProd_assoc hF1 hXYB' hYaa hXaa)
    rwa [add_zero, add_zero] at h
  have h3 := h4oi_f1ZProd_assoc hF1 hXa (by rwa [zero_add] at hYB) hYaa
  rw [zero_add, add_zero] at h3
  have h4 := h4oi_f1ZProd_congr hVto m 0 h3 (h4oi_f1ZEqOn_refl Vt (f1ZAdjoint 0 X))
  exact h4oi_f1ZEqOn_trans h1 (h4oi_f1ZEqOn_trans h2 h4)

private lemma h4oi_f1IsLocalOpMap_comp {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4oi_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4oi_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4oi_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_, fun m n P Q hP hQ => ?_, fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by rw [h2P.2 q hq]; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4oi_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4oi_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)

private lemma h4oi_f1IsSheafLocalOpMap_comp' {D1 D2 D3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2 : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (h1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (h2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) := by
  intro V1 V3 hV1o hV1c hV1s hV3o hV3c hV3s hmaps
  let V2 : Set F1PhasePt := D2 ∩ Φ1 ⁻¹' V1
  have hV2o : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hD2 hV1o
  have hV2c : f1IsConic V2 := fun q ⟨hq2, hq1⟩ c hc =>
    ⟨hD2c q hq2 c hc, by change Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_hom q hq2 c hc]; exact hV1c _ hq1 c hc⟩
  exact h4oi_f1IsLocalOpMap_comp
    (h1 V1 V2 hV1o hV1c hV1s hV2o hV2c Set.inter_subset_left fun _ h => h.2)
    (h2 V2 V3 hV2o hV2c Set.inter_subset_left hV3o hV3c hV3s fun q hq => ⟨hΦ2_maps (hV3s hq), hmaps hq⟩)
    (fun q hq => ⟨hΦ2_maps (hV3s hq), hmaps hq⟩)

private lemma h4oi_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4oi_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4oi_p9ToH2_linear :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt, invFun := h2ToP9Pt
      left_inv := h4oi_h2ToP9_p9ToH2, right_inv := h4oi_p9ToH2_h2ToP9
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4oi_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; grind

private lemma h4oi_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4oi_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4oi_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4oi_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4oi_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4oi_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4oi_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4oi_isOpen_f1ConicSector : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private lemma h4oi_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4oi_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4)
      exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2)
      exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4oi_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hf := fun k : Fin 3 => ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hs := fun k : Fin 3 => ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · exact hf 0
  · exact hf 1
  · exact (hs 1).fun_div (hs 0) hq
  · exact (hs 2).fun_div (hs 0) hq
  · exact hf 2

private lemma h4oi_analyticAt_c2p (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  have hp1 := fun k : Fin 5 => ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p
  have hp2 := (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4oi_analyticAt_prodMk ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · exact hp1 0
    · exact hp1 1
    · exact hp1 4
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · exact hp2
    · exact hp2.fun_mul (hp1 2)
    · exact hp2.fun_mul (hp1 3)

private lemma h4oi_f1ContactSymplect_analytic {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B) (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c := h4oi_analyticAt_f1PhaseToContact hq0
  have hΦ_an := (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  exact (h4oi_analyticAt_c2p _).comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4oi_analyticAt_prodMk hΦ_an ht_an)

private lemma h4oi_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private lemma h4oi_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4oi_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4oi_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4oi_atlasSame_trans hAt (h4oi_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4oi_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    h4oi_atlasSame_trans hAt1 (h4oi_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4oi_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4oi_atlasInChart_of_same hAt2 (h4oi_atlasSame_symm hAt2 hsame2) hj

private lemma h4oi_isOpen_atlasInChart_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {D : Set E} {g : E → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) (hDo : IsOpen D) (hHol : IsAtlasHolOn O phi D g) (j : ι) :
    IsOpen {x ∈ D | AtlasInChart O (g x) j} ∧
      DifferentiableOn ℂ (fun x => atlasCoord phi (g x) j) {x ∈ D | AtlasInChart O (g x) j} := by
  have hloc : ∀ x ∈ D, AtlasInChart O (g x) j →
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ N ⊆ D ∧
        (∀ y ∈ N, AtlasInChart O (g y) j) ∧
        DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
    intro x hxD hxj
    obtain ⟨k, hk_ev, hk_diff⟩ := hHol x hxD
    have hk_x : AtlasInChart O (g x) k := hk_ev.self_of_nhds
    have hkx_in : atlasCoord phi (g x) k ∈ O k j :=
      (h4oi_atlasInChart_of_same hAt
        (show AtlasSame O phi (g x) (k, atlasCoord phi (g x) k) from ⟨hk_x, rfl⟩) hxj).1
    have hev_in : ∀ᶠ y in 𝓝 x, atlasCoord phi (g y) k ∈ O k j :=
      hk_diff.continuousAt.eventually ((hAt.2.1 k j).1.mem_nhds hkx_in)
    have hev_all : ∀ᶠ y in 𝓝 x, y ∈ D ∧ AtlasInChart O (g y) k ∧ atlasCoord phi (g y) k ∈ O k j :=
      Filter.Eventually.and (hDo.mem_nhds hxD) (hk_ev.and hev_in)
    obtain ⟨N, hN_sub, hNo, hxN⟩ := mem_nhds_iff.mp hev_all
    have hN_j : ∀ y ∈ N, AtlasInChart O (g y) j ∧
        atlasCoord phi (g y) j = phi k j (atlasCoord phi (g y) k) := by
      intro y hy
      have ⟨_, hyk, hykj⟩ := hN_sub hy
      have h3 := hAt.2.2.2.2.2.2.1 (g y).1 k j (g y).2 hyk hykj
      exact ⟨h3.1, h3.2.symm⟩
    have hdiff_j : DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
      have hcomp := ((hAt.2.2.2.1 k j).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkx_in)).comp x hk_diff
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hNo.mem_nhds hxN] with y hy
      exact (hN_j y hy).2
    exact ⟨N, hNo, hxN, fun y hy => (hN_sub hy).1, fun y hy => (hN_j y hy).1, hdiff_j⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun x ⟨hxD, hxj⟩ => ?_, fun x ⟨hxD, hxj⟩ => ?_⟩
  · obtain ⟨N, hNo, hxN, hND, hNj, _⟩ := hloc x hxD hxj
    exact Filter.mem_of_superset (hNo.mem_nhds hxN) fun y hy => ⟨hND hy, hNj y hy⟩
  · obtain ⟨_, _, _, _, _, hdiff⟩ := hloc x hxD hxj
    exact hdiff.differentiableWithinAt

/-! ### 2. Local Darboux Tubes and Overlap Compatibility for `opCompPhaseMap` -/

private def h4oi_opCompDgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h4oi_opComp_good_props
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1o : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i))
    (hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    (i : ι) (j : κ) :
    let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
    let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
    let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
    IsOpen (h4oi_opCompDgood O1 O2 h i j) ∧
    f1IsConic (h4oi_opCompDgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (h4oi_opCompDgood O1 O2 h i j) ∧
    (∀ q ∈ h4oi_opCompDgood O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ h4oi_opCompDgood O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ h4oi_opCompDgood O1 O2 h i j →
      ∀ q1 ∈ W,
        let y1 := f1PhaseToContact q1
        ∃ (r1 : ℝ), 0 < r1 ∧
          AnalyticOnNhd ℂ Φ_c (Metric.ball y1 r1) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y1) r1) ∧
          AnalyticOnNhd ℂ c_c (Metric.ball y1 r1) ∧
          c_c y1 ≠ 0 ∧
          (∀ y ∈ Metric.ball y1 r1, ∀ v : P9Pt,
            p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y1, ΦInv_c (Φ_c y) = y) ∧
          (∀ᶠ z in 𝓝 (Φ_c y1), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y1) r1 ⊆ W ∧
          h2ConicTube (p9ToH2Pt (Φ_c y1)) r1 ⊆ O1.UOp i ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y1) r1,
            opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q) := by
  intro Φ_c ΦInv_c c_c
  have hDomInv := h4oi_isOpen_atlasInChart_hol (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4oi_isOpen_atlasInChart_hol (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr
      ⟨(j, y'), h4oi_atlasSame_refl hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hcoord := h4oi_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i, Φ_c y') i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      (by simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)]; exact hyV)
      (show AtlasInChart O2.OY (j, y') j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      hmFwd
    simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV),
      (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hyV, hcoord.1⟩, by dsimp only [ΦInv_c, atlasCoord]; rw [hcoord.2]; exact hy'V⟩⟩
  have hBs_inv : ∀ y ∈ B_s,
      AtlasInChart O1.OY (h.fInv (j, ΦInv_c y)) i ∧ Φ_c (ΦInv_c y) = y ∧ ΦInv_c y ∈ B_t := by
    intro y ⟨⟨hyV, hyIn⟩, hy'V⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp
      ⟨(i, y), h4oi_atlasSame_refl hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hcoord := h4oi_atlasMapsTo_coord hAt2 hAt1 hfInv
      (show AtlasInChart O2.OY (j, ΦInv_c y) j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      (by simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)]; exact hy'V)
      (show AtlasInChart O1.OY (i, y) i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      hmInv
    simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V),
      (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hy'V, hcoord.1⟩, by dsimp only [Φ_c, atlasCoord]; rw [hcoord.2]; exact hyV⟩⟩
  have hΦ_an : AnalyticOnNhd ℂ Φ_c B_t := hC2a.1.2.1 _ _ _ _ hBto (hDomInv.2.mono fun _ h => h.1)
  have hΦInv_an : AnalyticOnNhd ℂ ΦInv_c B_s := hC2a.1.2.1 _ _ _ _ hBso (hDomFwd.2.mono fun _ h => h.1)
  have hunit_an : AnalyticOnNhd ℂ (h.unit i j) B_s := hC2a.1.1 _ _ _ hBso ((hunit_d i j).mono fun _ h => h.1)
  have hc_ne : ∀ y' ∈ B_t, c_c y' ≠ 0 := fun y' hy' =>
    inv_ne_zero (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hc_an : AnalyticOnNhd ℂ c_c B_t := fun y' hy' =>
    ((hunit_an _ (hBt_fwd y' hy').2.2).comp (f := Φ_c) (hΦ_an y' hy')).inv
      (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hΦ_cont_eq : ∀ y' ∈ B_t, ∀ v : P9Pt,
      p81ContactForm (Φ_c y') (fderiv ℂ Φ_c y' v) = c_c y' * p81ContactForm y' v := by
    intro y' hy' v
    have ⟨hIn, hlr, hmem_s⟩ := hBt_fwd y' hy'
    have ⟨hu_ne, hu_c⟩ := hunit_c i (Φ_c y') j hy'.2 hIn
    have hcomp_id : ∀ᶠ w in 𝓝 y', ΦInv_c (Φ_c w) = w := by
      filter_upwards [hBto.mem_nhds hy'] with w hw; exact (hBt_fwd w hw).2.1
    have hfd_comp : fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v) = v := by
      have h1 : HasFDerivAt (ΦInv_c ∘ Φ_c)
          ((fderiv ℂ ΦInv_c (Φ_c y')).comp (fderiv ℂ Φ_c y')) y' :=
        (hΦInv_an _ hmem_s).differentiableAt.hasFDerivAt.comp y'
          (hΦ_an y' hy').differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (ΦInv_c ∘ Φ_c) (ContinuousLinearMap.id ℂ P9Pt) y' :=
        (hasFDerivAt_id y').congr_of_eventuallyEq hcomp_id
      exact congrFun (congrArg DFunLike.coe (h1.unique h2)) v
    have h2 := hu_c (fderiv ℂ Φ_c y' v)
    change O2.alphaY j (ΦInv_c (Φ_c y')) (fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v)) =
      h.unit i j (Φ_c y') * O1.alphaY i (Φ_c y') (fderiv ℂ Φ_c y' v) at h2
    rw [hlr, hfd_comp, hDarb2 j y' ((hVtgt j).2 hy'.1.1),
      hDarb1 i (Φ_c y') ((hVsrc i).2 hy'.2)] at h2
    dsimp only [c_c]; rw [h2]; field_simp [hu_ne]
  have hOp_eq : ∀ q : F1PhasePt, opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := fun q => by
    simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
  have hOp_cont_Bt : ContinuousOn (opCompPhaseMap O1 h i j) {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    ((h4oi_f1ContactSymplect_analytic hΦ_an hc_an hc_ne).continuousOn.mono
      fun q hq => ⟨(hUOp2o j).2.2 hq.1, hq.2⟩).congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4oi_continuousOn_f1PhaseToContact.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : h4oi_opCompDgood O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [h4oi_opCompDgood, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (h4oi_opCompDgood O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (h4oi_opCompDgood O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc,
      by simpa only [h4oi_f1PhaseToContact_smul _ hc] using hq.1.2.1,
      by simpa only [h4oi_f1PhaseToContact_smul _ hc] using hq.1.2.2.1, ?_⟩,
      by simpa only [h4oi_f1PhaseToContact_smul _ hc] using hq.2⟩
    rw [hOp_eq, h4oi_f1ContactSymplect_smul _ _ q hc, ← hOp_eq]
    exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4oi_f1ContactSymplect_smul _ _ q hc, ← hOp_eq],
    fun q hq => by
      have hbt : f1PhaseToContact q ∈ B_t := ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩
      exact ⟨(hBt_fwd _ hbt).1, (hBt_fwd _ hbt).2.1, (hunit_c i _ j hbt.2 (hBt_fwd _ hbt).1).1⟩,
    fun W hWo hWc hWs q1 hq1 => ?_⟩
  have hq1g := hWs hq1
  have hy1_bt : f1PhaseToContact q1 ∈ B_t := ⟨⟨hq1g.1.2.1, hq1g.1.2.2.1⟩, hq1g.2⟩
  have hy1_bs : Φ_c (f1PhaseToContact q1) ∈ B_s := (hBt_fwd _ hy1_bt).2.2
  obtain ⟨r_bt, hr_bt, hr_bt_sub⟩ := Metric.isOpen_iff.mp hBto _ hy1_bt
  obtain ⟨r_bs, hr_bs, hr_bs_sub⟩ := Metric.isOpen_iff.mp hBso _ hy1_bs
  have hq1_0 : q1.2 0 ≠ 0 := (hUOp2o j).2.2 hq1g.1.1
  have hW_emb : f1ContactToPhase (f1PhaseToContact q1) 1 ∈ W := by
    have hsc := hWc _ hq1 (q1.2 0)⁻¹ (inv_ne_zero hq1_0)
    have h1 := h4oi_f1ContactToPhase_smul (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4oi_f1ContactToPhase_phaseToContact hq1_0, inv_mul_cancel₀ hq1_0] at h1
    rw [h1] at hsc; exact hsc
  have hU1_emb : f1ContactToPhase (Φ_c (f1PhaseToContact q1)) 1 ∈ O1.UOp i := by
    have hmem := hq1g.1.2.2.2
    have hne : h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0 ≠ 0 :=
      mul_ne_zero (hunit_c i _ j hy1_bt.2 (hBt_fwd _ hy1_bt).1).1 hq1_0
    have hsc := (hUOp1o i).2 _ hmem (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ (inv_ne_zero hne)
    change ((f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).1,
      (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ •
        (f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).2) ∈
      O1.UOp i at hsc
    rw [h4oi_f1ContactToPhase_smul, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4oi_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4oi_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4oi_p9ToH2_linear
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4oi_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4oi_f1ContactToPhase_smul, mul_one, h4oi_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4oi_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4oi_f1ContactToPhase_smul, mul_one, h4oi_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc

private lemma h4oi_opCompPhaseMap_overlap
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i) (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 ⟨hy1'_oy, rfl⟩
    exact h4oi_atlasSame_trans hAt1 (h4oi_atlasSame_symm hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4oi_atlasSame_trans hAt1 hfI ⟨hq.2.2.2.2.1, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1)
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2)
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4oi_atlasSame_refl hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4oi_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1)
      (by simp only [atlasCoord, hy1_id]; exact hg1)
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1) hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4oi_atlasSame_refl hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2.1, rfl⟩⟩
    have hc := h4oi_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2)
      (by simp only [atlasCoord, hy2_id]; exact hg2)
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1) hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1 hg2 hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4oi_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4oi_f1PhaseToContact_contactToPhase _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1' = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ * (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private lemma h4oi_opCompDov_local_darboux
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY) (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1o : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i))
    (hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    {i2 : ι} {j1 j2 : κ} {W : Set F1PhasePt}
    (hWo : IsOpen W) (hWc : f1IsConic W) (hW_oop : W ⊆ O2.OOp j1 j2)
    (hW_good : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) W (h4oi_opCompDgood O1 O2 h i2 j2))
    (q0 : F1PhasePt) (hq0 : q0 ∈ W) :
    let y0' := f1PhaseToContact q0
    ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
      0 < r0 ∧
      AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
      AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
      AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
      c_c y0' ≠ 0 ∧
      (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
        p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
      (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
      (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
      h2ConicTube (p9ToH2Pt y0') r0 ⊆ W ∧
      h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ O1.UOp i2 ∧
      ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0,
        opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          f1ContactSymplect Φ_c c_c q := by
  intro y0'
  have hgood2 := h4oi_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i2 j2
  let q0'' := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q0
  have hy0'_oy : y0' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 (hW_oop hq0)
  have hq0_ne : q0.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 (hW_oop hq0)
  have hcy0_ne : O2.cY j1 j2 y0' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y0' hy0'_oy (hAt2.2.2.2.2.1 j1 j2 hy0'_oy)
    rw [hCon2.1.2.1 j1 y0' ((hAt2.2.1 j1 j2).2 hy0'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hp2c_q0'' : f1PhaseToContact q0'' = O2.phiY j1 j2 y0' :=
    h4oi_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy0_ne) hq0_ne)
  obtain ⟨r1, hr1, hΦ2_an, hΦ2Inv_an, hc2_an, hc2_ne, hΦ2_1f, hlr2, hrl2, _, hTube2_s, hOp2_eq⟩ :=
    hgood2.2.2.2.2.2 (h4oi_opCompDgood O1 O2 h i2 j2) hgood2.1 hgood2.2.1 Subset.rfl q0'' (hW_good hq0)
  rw [hp2c_q0''] at hΦ2_an hΦ2Inv_an hc2_an hc2_ne hΦ2_1f hlr2 hrl2 hTube2_s hOp2_eq
  let Φ2_c : P9Pt → P9Pt := fun z => atlasCoord O1.phiY (h.fInv (j2, z)) i2
  let Φ2Inv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i2, y)) j2
  let c2_c : P9Pt → ℂ := fun z => (h.unit i2 j2 (Φ2_c z))⁻¹
  let Φ_c : P9Pt → P9Pt := fun y => Φ2_c (O2.phiY j1 j2 y)
  let ΦInv_c : P9Pt → P9Pt := fun z => O2.phiY j2 j1 (Φ2Inv_c z)
  let c_c : P9Pt → ℂ := fun y => c2_c (O2.phiY j1 j2 y) * O2.cY j1 j2 y
  have hphi2_an := hC2a.1.2.1 P9Pt 5 (O2.OY j1 j2) (O2.phiY j1 j2) (hAt2.2.1 j1 j2).1 (hAt2.2.2.2.1 j1 j2)
  have hphi2Inv_an := hC2a.1.2.1 P9Pt 5 (O2.OY j2 j1) (O2.phiY j2 j1) (hAt2.2.1 j2 j1).1 (hAt2.2.2.2.1 j2 j1)
  have hcy2_an := hC2a.1.1 P9Pt (O2.OY j1 j2) (O2.cY j1 j2) (hAt2.2.1 j1 j2).1 (hCon2.1.1 j1 j2)
  have hy0''_oy : O2.phiY j1 j2 y0' ∈ O2.OY j2 j1 := hAt2.2.2.2.2.1 j1 j2 hy0'_oy
  have hW_emb : ∀ᶠ y in 𝓝 y0', f1ContactToPhase y 1 ∈ W := by
    have h1 : f1ContactToPhase y0' 1 ∈ W := by
      have hsc := hWc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_ne)
      have heq : (q0.1, (q0.2 0)⁻¹ • q0.2) = f1ContactToPhase y0' 1 := by
        have := h4oi_f1ContactToPhase_phaseToContact ((hOOp2_sub j1 j2).1 (hW_oop hq0))
        have h2 := congrArg (fun z : F1PhasePt => (z.1, (q0.2 0)⁻¹ • z.2)) this
        rw [h4oi_f1ContactToPhase_smul, inv_mul_cancel₀ hq0_ne] at h2; exact h2.symm
      rwa [← heq]
    exact (h4oi_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (hWo.mem_nhds h1)
  have h_y_ev : ∀ᶠ y in 𝓝 y0',
      y ∈ O2.OY j1 j2 ∧ O2.phiY j1 j2 y ∈ Metric.ball (O2.phiY j1 j2 y0') r1 ∧
      f1ContactToPhase y 1 ∈ W ∧ O2.cY j1 j2 y ≠ 0 ∧
      Φ2Inv_c (Φ2_c (O2.phiY j1 j2 y)) = O2.phiY j1 j2 y := by
    filter_upwards [(hAt2.2.1 j1 j2).1.mem_nhds hy0'_oy,
      (hphi2_an y0' hy0'_oy).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr1)),
      hW_emb, (hcy2_an y0' hy0'_oy).continuousAt.eventually_ne hcy0_ne,
      (hphi2_an y0' hy0'_oy).continuousAt.eventually hlr2] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have h_z_ev : ∀ᶠ z in 𝓝 (Φ_c y0'),
      z ∈ Metric.ball (Φ_c y0') r1 ∧ Φ2Inv_c z ∈ O2.OY j2 j1 ∧ Φ2_c (Φ2Inv_c z) = z := by
    have hinv0 : Φ2Inv_c (Φ_c y0') = O2.phiY j1 j2 y0' := hlr2.self_of_nhds
    have h2 := (hΦ2Inv_an (Φ_c y0') (Metric.mem_ball_self hr1)).continuousAt.eventually
      (show ∀ᶠ y : P9Pt in 𝓝 (Φ2Inv_c (Φ_c y0')), y ∈ O2.OY j2 j1 from by
        rw [hinv0]; exact (hAt2.2.1 j2 j1).1.mem_nhds hy0''_oy)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := Φ_c y0') hr1), h2, hrl2]
      with z h1 h2' h3
    exact ⟨h1, h2', h3⟩
  obtain ⟨r_y, hr_y, hr_y_sub⟩ := Metric.mem_nhds_iff.mp h_y_ev
  obtain ⟨r_z, hr_z, hr_z_sub⟩ := Metric.mem_nhds_iff.mp h_z_ev
  let r0 : ℝ := min (min r_y r_z) r1
  have hr0 : 0 < r0 := lt_min (lt_min hr_y hr_z) hr1
  have hr0_y : Metric.ball y0' r0 ⊆ Metric.ball y0' r_y :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hr0_z : Metric.ball (Φ_c y0') r0 ⊆ Metric.ball (Φ_c y0') r_z :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hr0_r1 : r0 ≤ r1 := min_le_right _ _
  obtain ⟨L, hL, _⟩ := h4oi_p9ToH2_linear
  refine ⟨r0, Φ_c, ΦInv_c, c_c, hr0, ?_, ?_, ?_, mul_ne_zero hc2_ne hcy0_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; have h1 := hr_y_sub (hr0_y hy); exact (hΦ2_an _ h1.2.1).comp (hphi2_an y h1.1)
  · intro z hz; have h1 := hr_z_sub (hr0_z hz); exact (hphi2Inv_an _ h1.2.1).comp (hΦ2Inv_an z h1.1)
  · intro y hy; have h1 := hr_y_sub (hr0_y hy); exact ((hc2_an _ h1.2.1).comp (hphi2_an y h1.1)).mul (hcy2_an y h1.1)
  · intro y hy v
    have h1 := hr_y_sub (hr0_y hy)
    have hhd : HasFDerivAt Φ_c
        ((fderiv ℂ Φ2_c (O2.phiY j1 j2 y)).comp (fderiv ℂ (O2.phiY j1 j2) y)) y :=
      (hΦ2_an _ h1.2.1).differentiableAt.hasFDerivAt.comp y (hphi2_an y h1.1).differentiableAt.hasFDerivAt
    rw [hhd.fderiv, ContinuousLinearMap.comp_apply, hΦ2_1f _ h1.2.1]
    have hcon := hCon2.2.2.2.2 j1 j2 y h1.1 v
    rw [hDarb2 j2 _ ((hAt2.2.1 j2 j1).2 (hAt2.2.2.2.2.1 j1 j2 h1.1)),
      hDarb2 j1 _ ((hAt2.2.1 j1 j2).2 h1.1)] at hcon
    rw [hcon]; dsimp only [c_c]; ring
  · filter_upwards [h_y_ev] with y hy
    dsimp only [ΦInv_c, Φ_c]; rw [hy.2.2.2.2, hAt2.2.2.2.2.2.1 j1 j2 y hy.1]
  · filter_upwards [h_z_ev] with z hz
    dsimp only [Φ_c, ΦInv_c]; rw [hAt2.2.2.2.2.2.1 j2 j1 _ hz.2.1, hz.2.2]
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r0 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4oi_norm_p9ToH2, h2]; exact hq.2
    have hsc := hWc _ (hr_y_sub (hr0_y hqb)).2.2.1 (q.2 0) hq.1
    rw [h4oi_f1ContactToPhase_smul, mul_one, h4oi_f1ContactToPhase_phaseToContact hq.1] at hsc; exact hsc
  · exact fun q hq => hTube2_s ⟨hq.1, hq.2.trans_le hr0_r1⟩
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r0 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4oi_norm_p9ToH2, h2]; exact hq.2
    have h1 := hr_y_sub (hr0_y hqb)
    let q'' := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q
    have hq''_ne : q''.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero h1.2.2.2.1) hq.1
    have hq''_p2c : f1PhaseToContact q'' = O2.phiY j1 j2 (f1PhaseToContact q) :=
      h4oi_f1PhaseToContact_contactToPhase _ hq''_ne
    have hq''_tube : q'' ∈ h2ConicTube (p9ToH2Pt (O2.phiY j1 j2 y0')) r1 := by
      refine ⟨hq''_ne, ?_⟩
      rw [hq''_p2c]
      have h2 : p9ToH2Pt (O2.phiY j1 j2 (f1PhaseToContact q) - O2.phiY j1 j2 y0') =
          p9ToH2Pt (O2.phiY j1 j2 (f1PhaseToContact q)) - p9ToH2Pt (O2.phiY j1 j2 y0') := by
        rw [← hL, map_sub, hL, hL]
      rw [← h2, h4oi_norm_p9ToH2]; simpa only [Metric.mem_ball, dist_eq_norm] using h1.2.1
    rw [hOp2_eq q'' hq''_tube]
    dsimp only [f1ContactSymplect, Φ_c, c_c]; rw [hq''_p2c]; congr 1
    dsimp only [q'', f1ContactSymplect, f1ContactToPhase, Φ2_c, c2_c]
    simp only [Matrix.cons_val_zero, inv_inv, mul_inv_rev]; ring

/-! ### 3. Clause (1): Operator Intertwiner `P i j` and Overlap Descent -/

private lemma h4oi_top_eq
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (c1 c2 : OpPhysicalComparison ι κ)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c1.affHom c1.spin)
    (hkOp1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
      (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j))
    (hTOp1 : ∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 c1.affHom i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (c1.TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (c1.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2)) (c1.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q =>
          opCompPhaseMap O1 c1.affHom i2 j2
            (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (c1.kOp i1 j1 (O1.phiOp i1 i2 A))
            (f1ZProd m 0
              (f1ZProd 0 m (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c1.kOp i2 j2 A)))
              (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2))))
    (hTOp2 : ∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 c2.affHom i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (c2.TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (c2.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)) (c2.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q =>
          opCompPhaseMap O1 c2.affHom i2 j2
            (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
            (f1ZProd m 0
              (f1ZProd 0 m (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c2.kOp i2 j2 A)))
              (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2))))
    (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym)
    (hWop_o : ∀ i j, IsOpen (W_op i j)) (hWop_c : ∀ i j, f1IsConic (W_op i j))
    (hWop_sub : ∀ i j, W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j)
    (hWop_g1 : ∀ i j, W_op i j ⊆ h4oi_opCompDgood O1 O2 c1.affHom i j)
    (hWop_g2 : ∀ i j, W_op i j ⊆ h4oi_opCompDgood O1 O2 c2.affHom i j)
    (hWop_phase : ∀ i j, ∀ q ∈ W_op i j,
      opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q)
    (hP_an : ∀ i j, f1ZIsAnalytic 0 (W_op i j) (P i j))
    (hP_unit : ∀ i j, f1FirstUnitClass (W_op i j) (P i j))
    (hP_ul : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne)
    (hP_ur : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne)
    (hP_conj : ∀ i j (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
      Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (c2.kOp i j A)
          (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))))
    (i1 i2 : ι) (j1 j2 : κ) :
    let W_ov : Set F1PhasePt :=
      {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 |
        q ∈ W_op i1 j1 ∧
        f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
    f1ZEqOn W_ov
      (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
      (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
    fun j => ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, (hO2.2.2.2.2.1 j).1⟩
  have hOOp2_sub : ∀ a b, O2.OOp a b ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp a b) (O2.OY a b) :=
    fun a b => ⟨(hO2.1.2.1 a b).2.2.trans (hO2.2.2.2.2.1 a).1, (hO2.2.2.2.2.2.1 a b).1⟩
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := fun i j => h4oi_opComp_good_props hC2a hAt1 hAt2 hO1.2.2.2.1 hO2.2.2.2.1 hUOp1o hUOp2o
    hArr1.2.2.2.2.1.1 hArr1.2.2.2.2.2.1.1 hArr1.2.2.2.2.2.2.1 hArr1.2.2.2.2.2.2.2.1 hbij1
    (fun a b => (hArr1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i j
  intro W_ov
  have hWov_eq : W_ov = {q ∈ O2.OOp j1 j2 |
      q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2 ∧
      opCompPhaseMap O1 c1.affHom i1 j1 q ∈ O1.OOp i1 i2} := by
    ext q; constructor
    · intro ⟨⟨hq1, _⟩, hqW1, hqW2⟩; exact ⟨hq1.1, hqW1, hqW2, hq1.2.2.2.2.2.1⟩
    · rintro ⟨hqO2, hqW1, hqW2, hqO1⟩
      have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hqO2
      have hy1'_oy : f1PhaseToContact q ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hqO2
      have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
        have hmul := hCon2.1.2.2 j1 j2 j1 _ hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
        rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
        intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
      have hp2c_2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          O2.phiY j1 j2 (f1PhaseToContact q) :=
        h4oi_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
      have h1 : q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 :=
        ⟨hqO2, (hWop_g1 i1 j1 hqW1).1.2.1, hp2c_2 ▸ (hWop_g1 i2 j2 hqW2).1.2.1, (hWop_g1 i1 j1 hqW1).1.2.2.1,
          hp2c_2 ▸ (hWop_g1 i2 j2 hqW2).1.2.2.1, hqO1, (hWop_g1 i2 j2 hqW2).1.2.2.2⟩
      have h2 : q ∈ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 :=
        ⟨hqO2, (hWop_g2 i1 j1 hqW1).1.2.1, hp2c_2 ▸ (hWop_g2 i2 j2 hqW2).1.2.1, (hWop_g2 i1 j1 hqW1).1.2.2.1,
          hp2c_2 ▸ (hWop_g2 i2 j2 hqW2).1.2.2.1, hWop_phase i1 j1 q hqW1 ▸ hqO1, (hWop_g2 i2 j2 hqW2).1.2.2.2⟩
      exact ⟨⟨h1, h2⟩, hqW1, hqW2⟩
  have hcs2_cont : ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := by
    have hphi_an := hC2a.1.2.1 P9Pt 5 (O2.OY j1 j2) (O2.phiY j1 j2) (hAt2.2.1 j1 j2).1 (hAt2.2.2.2.1 j1 j2)
    have hcy_an := hC2a.1.1 P9Pt (O2.OY j1 j2) (O2.cY j1 j2) (hAt2.2.1 j1 j2).1 (hCon2.1.1 j1 j2)
    have hcy_ne : ∀ y ∈ O2.OY j1 j2, O2.cY j1 j2 y ≠ 0 := fun y hy => by
      have hmul := hCon2.1.2.2 j1 j2 j1 y hy (hAt2.2.2.2.2.1 j1 j2 hy)
      rw [hCon2.1.2.1 j1 y ((hAt2.2.1 j1 j2).2 hy)] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    exact (h4oi_f1ContactSymplect_analytic hphi_an hcy_an hcy_ne).continuousOn.mono
      fun q hq => ⟨(hOOp2_sub j1 j2).1 hq, (hOOp2_sub j1 j2).2 hq⟩
  have hcs1_cont : ContinuousOn (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (O1.OOp i1 i2) := by
    have hphi_an := hC2a.1.2.1 P9Pt 5 (O1.OY i1 i2) (O1.phiY i1 i2) (hAt1.2.1 i1 i2).1 (hAt1.2.2.2.1 i1 i2)
    have hcy_an := hC2a.1.1 P9Pt (O1.OY i1 i2) (O1.cY i1 i2) (hAt1.2.1 i1 i2).1 (hCon1.1.1 i1 i2)
    have hcy_ne : ∀ y ∈ O1.OY i1 i2, O1.cY i1 i2 y ≠ 0 := fun y hy => by
      have hmul := hCon1.1.2.2 i1 i2 i1 y hy (hAt1.2.2.2.2.1 i1 i2 hy)
      rw [hCon1.1.2.1 i1 y ((hAt1.2.1 i1 i2).2 hy)] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    exact (h4oi_f1ContactSymplect_analytic hphi_an hcy_an hcy_ne).continuousOn.mono
      fun q hq => ⟨(hO1.2.2.2.2.1 i1).1 ((hO1.1.2.1 i1 i2).2.2 hq), (hO1.2.2.2.2.2.1 i1 i2).1 hq⟩
  have hWov_o : IsOpen W_ov := by
    rw [hWov_eq]
    have h1 := (hO2.1.2.1 j1 j2).1.inter (hWop_o i1 j1)
    have h2 := (hcs2_cont.mono Set.inter_subset_left).isOpen_inter_preimage h1 (hWop_o i2 j2)
    have h3 := ((hgood1 i1 j1).2.2.1.mono fun _ h => hWop_g1 i1 j1 h.1.2).isOpen_inter_preimage h2 (hO1.1.2.1 i1 i2).1
    convert h3 using 1; ext q; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have hWov_c : f1IsConic W_ov := by
    intro q hq c hc; rw [hWov_eq] at hq ⊢
    refine ⟨(hO2.1.2.1 j1 j2).2.1 q hq.1 c hc, hWop_c i1 j1 q hq.2.1 c hc, ?_, ?_⟩
    · rw [h4oi_f1ContactSymplect_smul _ _ q hc]; exact hWop_c i2 j2 _ hq.2.2.1 c hc
    · rw [(hgood1 i1 j1).2.2.2.1 q (hWop_g1 i1 j1 hq.2.1) c hc]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.2.2.2 c hc
  have hWov_sec : W_ov ⊆ f1ConicSector := fun _ h => (hOOp2_sub j1 j2).1 h.1.1.1
  let Φ_ov : F1PhasePt → F1PhasePt := fun q =>
    opCompPhaseMap O1 c1.affHom i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)
  let ψ_mid : F1ZSym → F1ZSym := fun A => O2.phiOp j1 j2 (c1.kOp i2 j2 A)
  let Q1 : F1ZSym := f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2))
  let Q2 : F1ZSym := f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)
  have hOv_comm : ∀ q ∈ W_ov,
      f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 c1.affHom i1 j1 q) = Φ_ov q := by
    intro q hq
    have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1.1.1
    have hy1'_oy : f1PhaseToContact q ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1.1.1
    have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
      have hmul := hCon2.1.2.2 j1 j2 j1 _ hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
      rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    have hp2c_2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
        O2.phiY j1 j2 (f1PhaseToContact q) :=
      h4oi_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
    exact h4oi_opCompPhaseMap_overlap hAt1 hAt2 hCon1 hCon2 hOOp2_sub
      (fun a => (hArr1.2.2.2.2.1.1 a).2) (fun b => (hArr1.2.2.2.2.2.1.1 b).2)
      hArr1.2.2.2.2.2.2.1 hArr1.2.2.2.2.2.2.2.1 hbij1
      (fun a1 a2 b1 b2 y y2 h1 h2 h3 h4 h5 => (hArr1.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 b1 b2 y y2 h1 h2 h3 h4 h5).1)
      hq.1.1 (hWop_g1 i1 j1 hq.2.1).2 (hp2c_2 ▸ (hWop_g1 i2 j2 hq.2.2).2) ((hgood1 i1 j1).2.2.2.2.1 q (hWop_g1 i1 j1 hq.2.1)).2.2
  have hψ_mid_sl : f1IsSheafLocalOpMap (O1.UOp i2) W_ov ψ_mid Φ_ov :=
    h4oi_f1IsSheafLocalOpMap_comp' (D2 := W_op i2 j2) (hWop_o i2 j2) (hWop_c i2 j2)
      ((hgood1 i2 j2).2.2.1.mono (hWop_g1 i2 j2))
      (fun q hq c hc => (hgood1 i2 j2).2.2.2.1 q (hWop_g1 i2 j2 hq) c hc) (fun _ h => h.2.2)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hkOp1 i2 j2 Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => (hWop_sub i2 j2 h).1) hmap)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hO2.2.1 j1 j2 Vs Vt hVso hVsc (hVs.trans fun _ h => (hWop_sub i2 j2 h).1.1)
          hVto hVtc (hVt.trans fun _ h => h.1.1.1) hmap)
  have hP1_an := h4oi_f1ZIsAnalytic_mono hWov_o hWov_c (fun _ h => h.2.1) (hP_an i1 j1)
  have hT1_an := h4oi_f1ZIsAnalytic_mono hWov_o hWov_c (fun _ h => h.1.1) (hTOp1 i1 i2 j1 j2).1
  have hT2_an := h4oi_f1ZIsAnalytic_mono hWov_o hWov_c (fun _ h => h.1.2) (hTOp2 i1 i2 j1 j2).1
  have hloc_phi2 := hO2.2.1 j1 j2 (W_op i2 j2) W_ov (hWop_o i2 j2) (hWop_c i2 j2)
    (fun _ h => (hWop_sub i2 j2 h).1.1) hWov_o hWov_c (fun _ h => h.1.1.1) (fun _ h => h.2.2)
  have hphiP2_an : f1ZIsAnalytic 0 W_ov (O2.phiOp j1 j2 (P i2 j2)) :=
    (hloc_phi2.2.2.2.2.1 0 (P i2 j2) (hP_an i2 j2)).1
  have hphiP2_unit := h4oi_f1FirstUnitClass_localOp hloc_phi2 (fun _ h => h.2.2) (hP_an i2 j2) (hP_unit i2 j2)
  have hphiP2_ul : f1ZEqOn W_ov (f1ZProd 0 0 (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2))) (O2.phiOp j1 j2 (P i2 j2))) f1ZOne := by
    have hP2a := h4oi_f1ZAdjoint_analytic hF1 (hP_an i2 j2)
    exact h4oi_f1ZEqOn_trans
      (h4oi_f1ZProd_congr hWov_o 0 0 (h4oi_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.2 0 _ (hP_an i2 j2))) (h4oi_f1ZEqOn_refl _ _))
      (h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.1 0 0 _ _ hP2a (hP_an i2 j2)))
        (h4oi_f1ZEqOn_trans (hloc_phi2.1 _ _ (hP_ul i2 j2)) hloc_phi2.2.1))
  have hphiP2_ur : f1ZEqOn W_ov (f1ZProd 0 0 (O2.phiOp j1 j2 (P i2 j2)) (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2)))) f1ZOne := by
    have hP2a := h4oi_f1ZAdjoint_analytic hF1 (hP_an i2 j2)
    exact h4oi_f1ZEqOn_trans
      (h4oi_f1ZProd_congr hWov_o 0 0 (h4oi_f1ZEqOn_refl _ _) (h4oi_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.2 0 _ (hP_an i2 j2))))
      (h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.1 0 0 _ _ (hP_an i2 j2) hP2a))
        (h4oi_f1ZEqOn_trans (hloc_phi2.1 _ _ (hP_ur i2 j2)) hloc_phi2.2.1))
  have hQ1_an : f1ZIsAnalytic 0 W_ov Q1 := by
    simpa [Q1] using h4oi_f1ZProd_analytic hF1 hT2_an hphiP2_an
  have hQ2_an : f1ZIsAnalytic 0 W_ov Q2 := by
    simpa [Q2] using h4oi_f1ZProd_analytic hF1 hP1_an hT1_an
  have hQ1_unit : f1FirstUnitClass W_ov Q1 := h4oi_f1FirstUnitClass_prod
    (h4oi_f1FirstUnitClass_mono (fun _ h => h.1.2) (hTOp2 i1 i2 j1 j2).2.1) hphiP2_unit
  have hQ2_unit : f1FirstUnitClass W_ov Q2 := h4oi_f1FirstUnitClass_prod
    (h4oi_f1FirstUnitClass_mono (fun _ h => h.2.1) (hP_unit i1 j1))
    (h4oi_f1FirstUnitClass_mono (fun _ h => h.1.1) (hTOp1 i1 i2 j1 j2).2.1)
  have hQ1_u := h4oi_f1ZProd_unitary hF1 hWov_o hT2_an hphiP2_an
    (h4oi_f1ZEqOn_mono (fun _ h => h.1.2) (hTOp2 i1 i2 j1 j2).2.2.1)
    (h4oi_f1ZEqOn_mono (fun _ h => h.1.2) (hTOp2 i1 i2 j1 j2).2.2.2.1) hphiP2_ul hphiP2_ur
  have hQ2_u := h4oi_f1ZProd_unitary hF1 hWov_o hP1_an hT1_an
    (h4oi_f1ZEqOn_mono (fun _ h => h.2.1) (hP_ul i1 j1))
    (h4oi_f1ZEqOn_mono (fun _ h => h.2.1) (hP_ur i1 j1))
    (h4oi_f1ZEqOn_mono (fun _ h => h.1.1) (hTOp1 i1 i2 j1 j2).2.2.1)
    (h4oi_f1ZEqOn_mono (fun _ h => h.1.1) (hTOp1 i1 i2 j1 j2).2.2.2.1)
  refine hC2a.2.2.2.2.1 (O1.UOp i2) W_ov Φ_ov ψ_mid Q1 Q2
    (hUOp1o i2).1 (hUOp1o i2).2 (hO1.2.2.2.2.1 i2).1 hWov_o hWov_c hWov_sec
    (fun q0 hq0 => h4oi_opCompDov_local_darboux hC2a hAt1 hAt2 hCon2 hO1.2.2.2.1 hO2.2.2.2.1 hUOp1o hUOp2o
      hOOp2_sub hArr1.2.2.2.2.1.1 hArr1.2.2.2.2.2.1.1 hArr1.2.2.2.2.2.2.1 hArr1.2.2.2.2.2.2.2.1 hbij1
      (fun a b => (hArr1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hArr1.2.2.2.2.2.2.2.2.2.2.2.1
      hWov_o hWov_c (fun _ h => h.1.1.1) (fun _ h => hWop_g1 i2 j2 h.2.2) q0 hq0)
    hψ_mid_sl hQ1_an hQ1_unit hQ1_u.1 hQ1_u.2 hQ2_an hQ2_unit hQ2_u.1 ?_
  intro Vs Vt hVso hVsc hVs hVto hVtc hVt hmap m A hA
  have hψA_an : f1ZIsAnalytic m Vt (ψ_mid A) :=
    ((hψ_mid_sl Vs Vt hVso hVsc hVs hVto hVtc hVt hmap).2.2.2.2.1 m A hA).1
  let V_mid1 : Set F1PhasePt := {z ∈ O1.OOp i1 i2 | f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) z ∈ Vs}
  have hVm1_o : IsOpen V_mid1 := hcs1_cont.isOpen_inter_preimage (hO1.1.2.1 i1 i2).1 hVso
  have hVm1_c : f1IsConic V_mid1 := fun z hz c hc =>
    ⟨(hO1.1.2.1 i1 i2).2.1 z hz.1 c hc, by rw [h4oi_f1ContactSymplect_smul _ _ z hc]; exact hVsc _ hz.2 c hc⟩
  have hOp1_Vt : Set.MapsTo (opCompPhaseMap O1 c1.affHom i1 j1) Vt V_mid1 := fun q hq =>
    ⟨(hVt hq).1.1.2.2.2.2.2.1, by rw [hOv_comm q (hVt hq)]; exact hmap hq⟩
  have hphi1A_an : f1ZIsAnalytic m V_mid1 (O1.phiOp i1 i2 A) :=
    ((hO1.2.1 i1 i2 Vs V_mid1 hVso hVsc hVs hVm1_o hVm1_c Set.inter_subset_left (fun _ h => h.2)).2.2.2.2.1 m A hA).1
  have hside2 : f1ZEqOn Vt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
      (f1ZProd m 0 (f1ZProd 0 m Q2 (ψ_mid A)) (f1ZAdjoint 0 Q2)) := by
    have hstep1 := hP_conj i1 j1 V_mid1 Vt hVm1_o hVm1_c (Set.inter_subset_left.trans (hO1.1.2.1 i1 i2).2.2)
      hVto hVtc (hVt.trans fun _ h => h.2.1) hOp1_Vt m (O1.phiOp i1 i2 A) hphi1A_an
    have hstep2 := (hTOp1 i1 i2 j1 j2).2.2.2.2 Vs Vt hVso hVsc hVs hVto hVtc
      (hVt.trans fun _ h => h.1.1) hmap m A hA
    have hstep3 := h4oi_f1ZProd_congr hVto m 0
      (h4oi_f1ZProd_congr hVto 0 m (h4oi_f1ZEqOn_refl Vt (P i1 j1)) hstep2)
      (h4oi_f1ZEqOn_refl Vt (f1ZAdjoint 0 (P i1 j1)))
    have hstep4 := h4oi_f1ZEqOn_symm (h4oi_f1ZAd_comp hF1 hVto
      (h4oi_f1ZIsAnalytic_mono hVto hVtc hVt hP1_an) (h4oi_f1ZIsAnalytic_mono hVto hVtc hVt hT1_an) hψA_an)
    exact h4oi_f1ZEqOn_trans hstep1 (h4oi_f1ZEqOn_trans hstep3 hstep4)
  let V_mid2 : Set F1PhasePt := {z ∈ W_op i2 j2 | opCompPhaseMap O1 c1.affHom i2 j2 z ∈ Vs}
  have hVm2_o : IsOpen V_mid2 :=
    ((hgood1 i2 j2).2.2.1.mono (hWop_g1 i2 j2)).isOpen_inter_preimage (hWop_o i2 j2) hVso
  have hVm2_c : f1IsConic V_mid2 := fun z hz c hc =>
    ⟨hWop_c i2 j2 z hz.1 c hc, by rw [(hgood1 i2 j2).2.2.2.1 z (hWop_g1 i2 j2 hz.1) c hc]; exact hVsc _ hz.2 c hc⟩
  have hmap2_Vt : Set.MapsTo (fun q => opCompPhaseMap O1 c2.affHom i2 j2
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) Vt Vs := fun q hq => by
    dsimp only; rw [← hWop_phase i2 j2 _ (hVt hq).2.2]; exact hmap hq
  have hside1 : f1ZEqOn Vt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
      (f1ZProd m 0 (f1ZProd 0 m Q1 (ψ_mid A)) (f1ZAdjoint 0 Q1)) := by
    have hstep1 := (hTOp2 i1 i2 j1 j2).2.2.2.2 Vs Vt hVso hVsc hVs hVto hVtc
      (hVt.trans fun _ h => h.1.2) hmap2_Vt m A hA
    have hconj2 := hP_conj i2 j2 Vs V_mid2 hVso hVsc hVs hVm2_o hVm2_c Set.inter_subset_left
      (fun _ h => h.2) m A hA
    have hloc_phi2_v := hO2.2.1 j1 j2 V_mid2 Vt hVm2_o hVm2_c
      (Set.inter_subset_left.trans fun _ h => (hWop_sub i2 j2 h).1.1)
      hVto hVtc (hVt.trans fun _ h => h.1.1.1) (fun q hq => ⟨(hVt hq).2.2, hmap hq⟩)
    have hk1_m2 : f1ZIsAnalytic m V_mid2 (c1.kOp i2 j2 A) :=
      ((hkOp1 i2 j2 Vs V_mid2 hVso hVsc hVs hVm2_o hVm2_c
        (Set.inter_subset_left.trans fun _ h => (hWop_sub i2 j2 h).1) (fun _ h => h.2)).2.2.2.2.1 m A hA).1
    have hP2_m2 := h4oi_f1ZIsAnalytic_mono hVm2_o hVm2_c Set.inter_subset_left (hP_an i2 j2)
    have hP2a_m2 := h4oi_f1ZAdjoint_analytic hF1 hP2_m2
    have hP2k1_m2 : f1ZIsAnalytic m V_mid2 (f1ZProd 0 m (P i2 j2) (c1.kOp i2 j2 A)) := by
      simpa [zero_add] using h4oi_f1ZProd_analytic hF1 hP2_m2 hk1_m2
    have hphi2_conj : f1ZEqOn Vt (O2.phiOp j1 j2 (c2.kOp i2 j2 A))
        (f1ZProd m 0 (f1ZProd 0 m (O2.phiOp j1 j2 (P i2 j2)) (ψ_mid A))
          (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2)))) :=
      h4oi_f1ZEqOn_trans (hloc_phi2_v.1 _ _ hconj2)
        (h4oi_f1ZEqOn_trans (hloc_phi2_v.2.2.2.2.2.1 m 0 _ _ hP2k1_m2 hP2a_m2)
          (h4oi_f1ZProd_congr hVto m 0
            (hloc_phi2_v.2.2.2.2.2.1 0 m _ _ hP2_m2 hk1_m2)
            (hloc_phi2_v.2.2.2.2.2.2 0 _ hP2_m2)))
    have hstep3 := h4oi_f1ZProd_congr hVto m 0
      (h4oi_f1ZProd_congr hVto 0 m (h4oi_f1ZEqOn_refl Vt (c2.TOp i1 i2 j1 j2)) hphi2_conj)
      (h4oi_f1ZEqOn_refl Vt (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)))
    have hstep4 := h4oi_f1ZEqOn_symm (h4oi_f1ZAd_comp hF1 hVto
      (h4oi_f1ZIsAnalytic_mono hVto hVtc hVt hT2_an) (h4oi_f1ZIsAnalytic_mono hVto hVtc hVt hphiP2_an) hψA_an)
    exact h4oi_f1ZEqOn_trans hstep1 (h4oi_f1ZEqOn_trans hstep3 hstep4)
  exact h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm hside1) hside2

private lemma h4oi_clause1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (c1 c2 : OpPhysicalComparison ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c1.affHom c1.spin)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (hCovTgt1 : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
      AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) ab1' ab2' z') j →
      ∀ t' : ℂ, t' ≠ 0 →
        f1ContactToPhase
          (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1' ab2' z') j) t' ∈ O2.UOp j)
    (hkOp1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
      (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j))
    (hkOp2 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c2.affHom i j)
      (c2.kOp i j) (opCompPhaseMap O1 c2.affHom i j))
    (hTOp1 : ∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 c1.affHom i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (c1.TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (c1.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2)) (c1.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q =>
          opCompPhaseMap O1 c1.affHom i2 j2
            (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (c1.kOp i1 j1 (O1.phiOp i1 i2 A))
            (f1ZProd m 0
              (f1ZProd 0 m (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c1.kOp i2 j2 A)))
              (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2))))
    (hTOp2 : ∀ i1 i2 j1 j2,
      let Dov := opCompDov O1 O2 c2.affHom i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (c2.TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (c2.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)) (c2.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q =>
          opCompPhaseMap O1 c2.affHom i2 j2
            (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
            (f1ZProd m 0
              (f1ZProd 0 m (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (c2.kOp i2 j2 A)))
              (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2))))
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin)) :
    ∃ (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym),
      (∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) ∧
        W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
        (∀ q ∈ W_op i j, opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q) ∧
        (∀ q ∈ W_op i j,
          let y' := f1PhaseToContact q
          let y1 := atlasCoord O1.phiY (c1.affHom.fInv (j, y')) i
          let y2 := atlasCoord O1.phiY (c2.affHom.fInv (j, y')) i
          y2 = y1 ∧ c2.affHom.unit i j y1 = c1.affHom.unit i j y1)) ∧
      (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O1.Q 0 ab1 ab2 z
        let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
        AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
        atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
        atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
        atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
        atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
        f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_op i j) ∧
      (∀ i j,
        f1ZIsAnalytic 0 (W_op i j) (P i j) ∧
        f1FirstUnitClass (W_op i j) (P i j) ∧
        f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne ∧
        f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
          Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (c2.kOp i j A)
              (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j)))) ∧
      (∀ i1 i2 j1 j2,
        let W_ov : Set F1PhasePt :=
          {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 |
            q ∈ W_op i1 j1 ∧
            f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
        f1ZEqOn W_ov
          (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
          (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2))) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
    fun j => ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, (hO2.2.2.2.2.1 j).1⟩
  have hCov1 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∀ i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) t ∈ O1.UOp i := by
    obtain ⟨W, hW0, _, hCov⟩ := hO1.2.2.2.2.2.2.2.2.1
    intro ab1 ab2 z t ht i hIn; exact (hCov 0 (mem_of_mem_nhds hW0) ab1 ab2 z t ht).1 i hIn
  obtain ⟨W, hW_nbhd, _, hW_maps, hW_unit⟩ := hEq.1.2
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hbij2 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c2.affHom.Vtgt c2.affHom.fInv q p :=
    fun p q => ⟨hArr2.2.2.2.2.2.2.2.2.1 p q, hArr2.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := fun i j => h4oi_opComp_good_props hC2a hAt1 hAt2 hO1.2.2.2.1 hO2.2.2.2.1 hUOp1o hUOp2o
    hArr1.2.2.2.2.1.1 hArr1.2.2.2.2.2.1.1 hArr1.2.2.2.2.2.2.1 hArr1.2.2.2.2.2.2.2.1 hbij1
    (fun a b => (hArr1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i j
  have hgood2 := fun i j => h4oi_opComp_good_props hC2a hAt1 hAt2 hO1.2.2.2.1 hO2.2.2.2.1 hUOp1o hUOp2o
    hArr2.2.2.2.2.1.1 hArr2.2.2.2.2.2.1.1 hArr2.2.2.2.2.2.2.1 hArr2.2.2.2.2.2.2.2.1 hbij2
    (fun a b => (hArr2.2.2.2.2.2.2.2.2.2.2.1 a b).1) hArr2.2.2.2.2.2.2.2.2.2.2.2.1 i j
  let W_sat : ι → Set P9Pt := fun i => {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W (i, y)}
  have hWsat_o : ∀ i, IsOpen (W_sat i) := by
    intro i
    have heq : W_sat i = ⋃ k : ι, {y ∈ O1.OY i k | O1.phiY i k y ∈ W k} := by
      ext y; simp only [W_sat, Set.mem_ofPred_eq, Set.mem_iUnion, AtlasIn, AtlasSame]
      constructor
      · rintro ⟨_, ⟨k, z⟩, ⟨hyk, hphi⟩, hzW⟩; exact ⟨k, hyk, hphi ▸ hzW⟩
      · rintro ⟨k, hyk, hphiW⟩; exact ⟨(hAt1.2.1 i k).2 hyk, ⟨k, O1.phiY i k y⟩, ⟨hyk, rfl⟩, hphiW⟩
    rw [heq]
    exact isOpen_iUnion fun k =>
      (hAt1.2.2.2.1 i k).continuousOn.isOpen_inter_preimage (hAt1.2.1 i k).1 (hW_nbhd.1 k).1
  let W_op : ι → κ → Set F1PhasePt := fun i j =>
    {q ∈ h4oi_opCompDgood O1 O2 c1.affHom i j ∩ h4oi_opCompDgood O1 O2 c2.affHom i j |
      atlasCoord O1.phiY (c1.affHom.fInv (j, f1PhaseToContact q)) i ∈ W_sat i}
  have hWop_o : ∀ i j, IsOpen (W_op i j) := by
    intro i j; rw [isOpen_iff_mem_nhds]; intro q ⟨⟨hq1, hq2⟩, hqW⟩
    obtain ⟨r1, hr1, hΦ_an, _⟩ :=
      (hgood1 i j).2.2.2.2.2 (h4oi_opCompDgood O1 O2 c1.affHom i j) (hgood1 i j).1 (hgood1 i j).2.1 Subset.rfl q hq1
    have hq_ne : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 hq1.1.1
    have hcont : ContinuousAt (fun z : F1PhasePt =>
        atlasCoord O1.phiY (c1.affHom.fInv (j, f1PhaseToContact z)) i) q :=
      (hΦ_an _ (Metric.mem_ball_self hr1)).continuousAt.comp
        (h4oi_continuousOn_f1PhaseToContact.continuousAt (h4oi_isOpen_f1ConicSector.mem_nhds hq_ne))
    exact Filter.mem_of_superset
      (Filter.inter_mem (((hgood1 i j).1.inter (hgood2 i j).1).mem_nhds ⟨hq1, hq2⟩)
        (hcont.eventually ((hWsat_o i).mem_nhds hqW)))
      fun _ hz => hz
  have hWop_c : ∀ i j, f1IsConic (W_op i j) := fun i j q ⟨⟨hq1, hq2⟩, hqW⟩ c hc =>
    ⟨⟨(hgood1 i j).2.1 q hq1 c hc, (hgood2 i j).2.1 q hq2 c hc⟩, by rw [h4oi_f1PhaseToContact_smul q hc]; exact hqW⟩
  have hWop_sub : ∀ i j, W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j :=
    fun _ _ _ hq => ⟨hq.1.1.1, hq.1.2.1⟩
  have hWop_coord_unit : ∀ i j, ∀ q ∈ W_op i j,
      let y' := f1PhaseToContact q
      let y1 := atlasCoord O1.phiY (c1.affHom.fInv (j, y')) i
      let y2 := atlasCoord O1.phiY (c2.affHom.fInv (j, y')) i
      y2 = y1 ∧ c2.affHom.unit i j y1 = c1.affHom.unit i j y1 := by
    intro i j q ⟨⟨hq1, hq2⟩, hqW⟩ y' y1 y2
    have hf1 := (hgood1 i j).2.2.2.2.1 q hq1
    have hf2 := (hgood2 i j).2.2.2.2.1 q hq2
    have hy1_id : O1.phiY i i y1 = y1 := (hAt1.2.2.1 i).2 y1 ((hArr1.2.2.2.2.1.1 i).2 hq1.2)
    have hy'_id : O2.phiY j j y' = y' := (hAt2.2.2.1 j).2 y' ((hArr1.2.2.2.2.2.1.1 j).2 hq1.1.2.1)
    have hmt1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (i, y1) (j, y') :=
      ⟨(i, y1), h4oi_atlasSame_refl hAt1 ((hArr1.2.2.2.2.1.1 i).2 hq1.2), hq1.2, ⟨hf1.1, hf1.2.1⟩⟩
    have hmt2_inv := (hbij2 (i, y1) (j, y')).mp ((hW_maps (i, y1) (j, y') hqW.2).mp hmt1)
    have hIn_j : AtlasInChart O2.OY (j, y') j := by
      rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hArr2.2.2.2.2.2.1.1 j).2 hq2.1.2.1
    have hIn_i : AtlasInChart O1.OY (i, y1) i := by
      rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hArr1.2.2.2.2.1.1 i).2 hq1.2
    have hcoord := h4oi_atlasMapsTo_coord hAt2 hAt1 hArr2.2.2.2.2.2.2.2.1 hIn_j
      (by simp only [atlasCoord, hy'_id]; exact hq2.1.2.1) hIn_i hmt2_inv
    have hy2_eq : y2 = y1 := by dsimp only [y2]; simpa only [atlasCoord, hy'_id, hy1_id] using hcoord.2
    have hunit_eq : c2.affHom.unit i j y1 = c1.affHom.unit i j y1 := by
      have hu := (hW_unit i i j y1 y1 hq1.2 (hy2_eq ▸ hq2.2) hqW.2
        (h4oi_atlasSame_refl hAt1 ((hArr1.2.2.2.2.1.1 i).2 hq1.2)) hf1.1 (hy2_eq ▸ hf2.1)).1
      dsimp only [opToCalibratedAffine] at hu
      rw [hCon1.1.2.1 i y1 ((hArr1.2.2.2.2.1.1 i).2 hq1.2), mul_one] at hu; exact hu
    exact ⟨hy2_eq, hunit_eq⟩
  have hWop_phase : ∀ i j, ∀ q ∈ W_op i j,
      opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q := by
    intro i j q hq; obtain ⟨hy_eq, hu_eq⟩ := hWop_coord_unit i j q hq
    dsimp only [opCompPhaseMap]; rw [hy_eq, hu_eq]
  have hWop_sky : ∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
      t' ≠ 0 →
      let p := O1.Q 0 ab1 ab2 z
      let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
      AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
      atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i → atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
      atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j → atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
      f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_op i j := by
    intro i j ab1 ab2 z ab1' ab2' z' t' ht' p p' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2
    let y := atlasCoord O1.phiY p i; let y' := atlasCoord O2.phiY p' j
    have hp2c : f1PhaseToContact (f1ContactToPhase y' t') = y' :=
      h4oi_f1PhaseToContact_contactToPhase y' ht'
    have hq_u2 : f1ContactToPhase y' t' ∈ O2.UOp j := hCovTgt1 ab1' ab2' z' j hIn2 t' ht'
    have hinv1 := h4oi_atlasMapsTo_coord hAt2 hAt1 hArr1.2.2.2.2.2.2.2.1 hIn2 hy1' hIn1 ((hbij1 p p').mp hm1)
    have hinv2 := h4oi_atlasMapsTo_coord hAt2 hAt1 hArr2.2.2.2.2.2.2.2.1 hIn2 hy2' hIn1 ((hbij2 p p').mp hm2)
    have hfwd1 := h4oi_atlasMapsTo_coord hAt1 hAt2 hArr1.2.2.2.2.2.2.1 hIn1 hy1 hIn2 hm1
    have hfwd2 := h4oi_atlasMapsTo_coord hAt1 hAt2 hArr2.2.2.2.2.2.2.1 hIn1 hy2 hIn2 hm2
    have hu1_ne : c1.affHom.unit i j y ≠ 0 := (hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy1 hfwd1.1).1
    have hu2_ne : c2.affHom.unit i j y ≠ 0 := (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy2 hfwd2.1).1
    have hgood1_mem : f1ContactToPhase y' t' ∈ h4oi_opCompDgood O1 O2 c1.affHom i j := by
      refine ⟨⟨hq_u2, by rw [hp2c]; exact hy1', by rw [hp2c]; exact hinv1.1, ?_⟩, ?_⟩
      · dsimp only [opCompPhaseMap]; rw [hp2c, hinv1.2]
        exact hCov1 ab1 ab2 z (c1.affHom.unit i j y * t') (mul_ne_zero hu1_ne ht') i hIn1
      · rw [hp2c, hinv1.2]; exact hy1
    have hgood2_mem : f1ContactToPhase y' t' ∈ h4oi_opCompDgood O1 O2 c2.affHom i j := by
      refine ⟨⟨hq_u2, by rw [hp2c]; exact hy2', by rw [hp2c]; exact hinv2.1, ?_⟩, ?_⟩
      · dsimp only [opCompPhaseMap]; rw [hp2c, hinv2.2]
        exact hCov1 ab1 ab2 z (c2.affHom.unit i j y * t') (mul_ne_zero hu2_ne ht') i hIn1
      · rw [hp2c, hinv2.2]; exact hy2
    refine ⟨⟨hgood1_mem, hgood2_mem⟩, ?_⟩
    change atlasCoord O1.phiY (c1.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i ∈ W_sat i
    rw [hp2c, hinv1.2]
    refine ⟨(hArr1.2.2.2.2.1.1 i).2 hy1, ?_⟩
    obtain ⟨r, hpr, hrW⟩ := hW_nbhd.2 p ⟨ab1, ab2, z, rfl⟩
    exact ⟨r, h4oi_atlasSame_trans hAt1 (h4oi_atlasSame_symm hAt1 ⟨hIn1, rfl⟩) hpr, hrW⟩
  have hP_ex : ∀ i j, ∃ Pij : F1ZSym,
      f1ZIsAnalytic 0 (W_op i j) Pij ∧
      f1FirstUnitClass (W_op i j) Pij ∧
      f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 Pij) Pij) f1ZOne ∧
      f1ZEqOn (W_op i j) (f1ZProd 0 0 Pij (f1ZAdjoint 0 Pij)) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
        Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (c2.kOp i j A)
            (f1ZProd m 0 (f1ZProd 0 m Pij (c1.kOp i j A)) (f1ZAdjoint 0 Pij))) := by
    intro i j
    refine hC2a.2.2.2.2.2 (O1.UOp i) (W_op i j) (opCompPhaseMap O1 c1.affHom i j)
      (c1.kOp i j) (c2.kOp i j)
      (hUOp1o i).1 (hUOp1o i).2 (hO1.2.2.2.2.1 i).1
      (hWop_o i j) (hWop_c i j) ((hWop_sub i j).trans fun q hq => (hUOp2o j).2.2 hq.1.1)
      (fun q0 hq0 => by
        obtain ⟨r1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          (hgood1 i j).2.2.2.2.2 (W_op i j) (hWop_o i j) (hWop_c i j) (fun _ h => h.1.1) q0 hq0
        exact ⟨r1, _, _, _, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hkOp1 i j Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => (hWop_sub i j h).1) hmap)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap => by
        have hmap2 : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) Vt Vs := fun q hq => by
          rw [← hWop_phase i j q (hVt hq)]; exact hmap hq
        have hloc := hkOp2 i j Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => (hWop_sub i j h).2) hmap2
        refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, fun m P hP => ?_,
          hloc.2.2.2.2.2.1, hloc.2.2.2.2.2.2⟩
        obtain ⟨hAn, hPr⟩ := hloc.2.2.2.2.1 m P hP
        exact ⟨hAn, fun q hq => by dsimp only; rw [hPr q hq, hWop_phase i j q (hVt hq)]⟩)
  choose P hP_an hP_unit hP_ul hP_ur hP_conj using hP_ex
  exact ⟨W_op, P,
    fun i j => ⟨hWop_o i j, hWop_c i j, hWop_sub i j, hWop_phase i j, hWop_coord_unit i j⟩,
    hWop_sky,
    fun i j => ⟨hP_an i j, hP_unit i j, hP_ul i j, hP_ur i j, hP_conj i j⟩,
    fun i1 i2 j1 j2 => h4oi_top_eq hF1 hC2a hO1 hO2 c1 c2 hArr1 hkOp1 hTOp1 hTOp2
      W_op P hWop_o hWop_c hWop_sub (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.1.2)
      hWop_phase hP_an hP_unit hP_ul hP_ur hP_conj i1 i2 j1 j2⟩

/-! ### 4. Clause (2): Exact Counit Uniqueness -/

private lemma h4oi_counit_unique
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (c1 c2 : OpPhysicalComparison ι κ) (P P' : ι → κ → F1ZSym)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c1.affHom c1.spin)
    (hkOp1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
      (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j))
    (hP : OpNormalizedCompIsoV2 O1 O2 c1 c2 P)
    (hP' : OpNormalizedCompIsoV2 O1 O2 c1 c2 P') :
    ∃ W_eq : ι → κ → Set F1PhasePt,
      (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
        W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
        f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
      (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O1.Q 0 ab1 ab2 z
        let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
        AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
        atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i → atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
        atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j → atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
        f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
    fun j => ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, (hO2.2.2.2.2.1 j).1⟩
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hArr1.2.2.2.2.2.2.2.2.1 p q, hArr1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := fun i j => h4oi_opComp_good_props hC2a hAt1 hAt2 hO1.2.2.2.1 hO2.2.2.2.1 hUOp1o hUOp2o
    hArr1.2.2.2.2.1.1 hArr1.2.2.2.2.2.1.1 hArr1.2.2.2.2.2.2.1 hArr1.2.2.2.2.2.2.2.1 hbij1
    (fun a b => (hArr1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hArr1.2.2.2.2.2.2.2.2.2.2.2.1 i j
  obtain ⟨W1, hW1_p, hW1_sky, hW1_P, _⟩ := hP.2
  obtain ⟨W2, hW2_p, hW2_sky, hW2_P, _⟩ := hP'.2
  let W_eq : ι → κ → Set F1PhasePt := fun i j => W1 i j ∩ W2 i j ∩ h4oi_opCompDgood O1 O2 c1.affHom i j
  refine ⟨W_eq, fun i j => ?_, fun i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2 => ?_⟩
  · have hWo := ((hW1_p i j).1.inter (hW2_p i j).1).inter (hgood1 i j).1
    have hWc : f1IsConic (W_eq i j) := fun q hq c hc =>
      ⟨⟨(hW1_p i j).2.1 q hq.1.1 c hc, (hW2_p i j).2.1 q hq.1.2 c hc⟩, (hgood1 i j).2.1 q hq.2 c hc⟩
    have hWsub : W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j :=
      fun _ h => (hW1_p i j).2.2.1 h.1.1
    refine ⟨hWo, hWc, hWsub, ?_⟩
    refine hC2a.2.2.2.2.1 (O1.UOp i) (W_eq i j) (opCompPhaseMap O1 c1.affHom i j)
      (c1.kOp i j) (P' i j) (P i j)
      (hUOp1o i).1 (hUOp1o i).2 (hO1.2.2.2.2.1 i).1 hWo hWc (hWsub.trans fun _ h => (hUOp2o j).2.2 h.1.1)
      (fun q0 hq0 => by
        obtain ⟨r1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          (hgood1 i j).2.2.2.2.2 (W_eq i j) hWo hWc (fun _ h => h.2) q0 hq0
        exact ⟨r1, _, _, _, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hkOp1 i j Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => (hWsub h).1) hmap)
      (h4oi_f1ZIsAnalytic_mono hWo hWc (fun _ h => h.1.2) (hW2_P i j).1)
      (h4oi_f1FirstUnitClass_mono (fun _ h => h.1.2) (hW2_P i j).2.1)
      (h4oi_f1ZEqOn_mono (fun _ h => h.1.2) (hW2_P i j).2.2.1)
      (h4oi_f1ZEqOn_mono (fun _ h => h.1.2) (hW2_P i j).2.2.2.1)
      (h4oi_f1ZIsAnalytic_mono hWo hWc (fun _ h => h.1.1) (hW1_P i j).1)
      (h4oi_f1FirstUnitClass_mono (fun _ h => h.1.1) (hW1_P i j).2.1)
      (h4oi_f1ZEqOn_mono (fun _ h => h.1.1) (hW1_P i j).2.2.1)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap m A hA => by
        have hmap2 : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) Vt Vs := fun q hq => by
          rw [← (hW1_p i j).2.2.2 q (hVt hq).1.1]; exact hmap hq
        have h1 := (hW2_P i j).2.2.2.2.1 Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => h.1.2) hmap hmap2 m A hA
        have h2 := (hW1_P i j).2.2.2.2.1 Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => h.1.1) hmap hmap2 m A hA
        exact h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm h1) h2)
  · let p := O1.Q 0 ab1 ab2 z; let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
    have h1 := hW1_sky i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2
    have h2 := hW2_sky i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2
    have hinv1 := h4oi_atlasMapsTo_coord hAt2 hAt1 hArr1.2.2.2.2.2.2.2.1 hIn2 hy1' hIn1 ((hbij1 p p').mp hm1)
    refine ⟨⟨h1, h2⟩, ((hW1_p i j).2.2.1 h1).1, ?_⟩
    rw [h4oi_f1PhaseToContact_contactToPhase _ ht', hinv1.2]; exact hy1

/-! ### 5. Clause (3): Reflexivity, Symmetry, and Transitivity of `OpPhysicalHomEquivV2` -/

private lemma h4oi_aff_refl {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (spin : FullSpinGroup.Spin)
    (hA : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h spin) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h h := by
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCo2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hTor2 : IsCalibratedAffineTorsor O2.UY O2.OY O2.phiY O2.cY O2.u1Shift := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  rcases hA with ⟨_, _, _, _, hVsrc, _, _, _, _, _, _, _, hTrans, _⟩
  refine ⟨Filter.EventuallyEq.rfl, h.Vsrc, hVsrc, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl, ?_⟩
  intro i i2 j y y2 hy hy2 _ hsame hj1 hj2
  have htr := hTrans i i2 j j y y2 hy hy2 hsame hj1 hj2
  have hy' : atlasCoord O2.phiY (h.f (i, y)) j ∈ O2.UY j := (hAt2.2.1 j _).2 (hAt2.2.2.2.2.1 _ j hj1)
  have hcj := hCo2.1.2.1 j _ hy'
  have haj := hTor2.2.1 j _ hy'
  exact ⟨by simpa [opToCalibratedAffine, hcj] using htr.1,
    by simpa [opToCalibratedAffine, hcj, haj] using htr.2⟩

private lemma h4oi_aff_symm {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (h1 h2 : CalibratedAffineHom ι κ) (s1 s2 : FullSpinGroup.Spin)
    (hA1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h1 s1)
    (hA2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h2 s2)
    (heq : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2 h1 := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCo1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hTor1 : IsCalibratedAffineTorsor O1.UY O1.OY O1.phiY O1.cY O1.u1Shift := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  rcases heq with ⟨hbase, W, hW, hWin, hWmap, hWus⟩
  rcases hA1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPull1, _, _⟩
  rcases hA2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPull2, _, _⟩
  refine ⟨hbase.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hWmap p q hp).symm, ?_⟩
  intro i i2 j y y2 hy hy2 hinW hsame hj2 hj1
  have hsame' := h4oi_atlasSame_symm hAt1 hsame
  have hinW' : AtlasIn O1.OY O1.phiY W (i2, y2) := by
    obtain ⟨r, hr, hrW⟩ := hinW; exact ⟨r, h4oi_atlasSame_trans hAt1 hsame' hr, hrW⟩
  have hrev := hWus i2 i j y2 y hy2 hy hinW' hsame' hj1 hj2
  dsimp only [opToCalibratedAffine] at hrev
  have hphi_eq : O1.phiY i i2 y = y2 := hsame.2
  have hc_mul : O1.cY i2 i y2 * O1.cY i i2 y = 1 := by
    have h := hCo1.1.2.2 i i2 i y hsame.1 (by simpa [hphi_eq] using hsame'.1)
    simpa [hphi_eq] using h.trans (hCo1.1.2.1 i y ((hAt1.2.1 i i2).2 hsame.1))
  have hc_ne : O1.cY i i2 y ≠ 0 := right_ne_zero_of_mul_eq_one hc_mul
  have hc_inv : O1.cY i2 i y2 = (O1.cY i i2 y)⁻¹ := eq_inv_of_mul_eq_one_left hc_mul
  have ha_sum : O1.u1Shift i2 i y2 + (O1.cY i2 i y2)⁻¹ * O1.u1Shift i i2 y = 0 := by
    have h := hTor1.2.2 i i2 i y hsame.1 (by simpa [hphi_eq] using hsame'.1)
    rw [hTor1.2.1 i y ((hAt1.2.1 i i2).2 hsame.1), hphi_eq] at h; exact h.symm
  have hunit : h1.unit i2 j y2 * O1.cY i i2 y = h2.unit i j y := by
    rw [← hrev.1, hc_inv, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  have hu1_ne : h1.unit i2 j y2 ≠ 0 := (hPull1 i2 y2 j hy2 hj1).1
  have hu2_ne : h2.unit i j y ≠ 0 := (hPull2 i y j hy hj2).1
  refine ⟨hunit, ?_⟩
  have hu1_inv : (h1.unit i2 j y2)⁻¹ = (h2.unit i j y)⁻¹ * O1.cY i i2 y := by
    apply mul_left_cancel₀ hu1_ne
    rw [mul_inv_cancel₀ hu1_ne, ← mul_assoc, mul_comm (h1.unit i2 j y2),
      mul_assoc, hunit, inv_mul_cancel₀ hu2_ne]
  calc (h1.unit i2 j y2)⁻¹ * O1.u1Shift i i2 y + h1.shift i2 j y2
      = (h2.unit i j y)⁻¹ * O1.cY i i2 y * O1.u1Shift i i2 y +
          ((h2.unit i j y)⁻¹ * O1.u1Shift i2 i y2 + h2.shift i j y) := by rw [hu1_inv, ← hrev.2]
    _ = (h2.unit i j y)⁻¹ * (O1.u1Shift i2 i y2 + (O1.cY i2 i y2)⁻¹ * O1.u1Shift i i2 y) +
          h2.shift i j y := by rw [hc_inv, inv_inv]; ring
    _ = h2.shift i j y := by rw [ha_sum, mul_zero, zero_add]

private lemma h4oi_aff_trans {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h1 h2 h3 : CalibratedAffineHom ι κ) (s1 s2 s3 : FullSpinGroup.Spin)
    (hA1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h1 s1)
    (hA2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h2 s2)
    (hA3 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 h3 s3)
    (heq12 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2)
    (heq23 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2 h3) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h3 := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCo1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hTor1 : IsCalibratedAffineTorsor O1.UY O1.OY O1.phiY O1.cY O1.u1Shift := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  rcases heq12 with ⟨hb12, W12, hW12, hWin12, hWmap12, hWus12⟩
  rcases heq23 with ⟨hb23, W23, hW23, hWin23, hWmap23, hWus23⟩
  rcases hA1 with ⟨_, _, _, _, hVsrc1, _, _, _, _, _, _, _, _, _⟩
  rcases hA2 with ⟨_, _, _, _, _, _, hMap2, _, _, _, _, _, _, _⟩
  rcases hA3 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPull3, _, _⟩
  let W13 : ι → Set P9Pt := fun i =>
    {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W12 (i, y) ∧ AtlasIn O1.OY O1.phiY W23 (i, y)}
  have hOpenIn : ∀ W : ι → Set P9Pt, (∀ k, IsOpen (W k)) → ∀ i,
      IsOpen {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W (i, y)} := fun W hOW i => by
    have hEq : {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W (i, y)} =
        ⋃ k : ι, (O1.OY i k ∩ (O1.phiY i k) ⁻¹' (W k)) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, AtlasIn, AtlasSame]
      constructor
      · rintro ⟨_, ⟨⟨k, z⟩, ⟨hyk, hEq⟩, hzW⟩⟩; rw [← hEq] at hzW; exact ⟨k, hyk, hzW⟩
      · rintro ⟨k, hyk, hzk⟩; exact ⟨(hAt1.2.1 i k).2 hyk, ⟨(k, O1.phiY i k y), ⟨hyk, rfl⟩, hzk⟩⟩
    rw [hEq]
    exact isOpen_iUnion fun k =>
      (hAt1.2.2.2.1 i k).continuousOn.isOpen_inter_preimage (hAt1.2.1 i k).1 (hOW k)
  have hAtlasIn_same : ∀ W p q, AtlasSame O1.OY O1.phiY p q → AtlasIn O1.OY O1.phiY W p →
      AtlasIn O1.OY O1.phiY W q := fun W p q hs ⟨r, hpr, hrW⟩ =>
    ⟨r, h4oi_atlasSame_trans hAt1 (h4oi_atlasSame_symm hAt1 hs) hpr, hrW⟩
  have hW13_nbhd : IsAtlasNbhd O1.UY O1.OY O1.phiY W13 {p | ∃ ab1 ab2 z, p = O1.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨?_, fun y hy => hy.1⟩, fun p hp => ?_⟩
    · have hEq : W13 i = {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W12 (i, y)} ∩
          {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W23 (i, y)} := by ext y; simp [W13, and_assoc]
      rw [hEq]; exact (hOpenIn W12 (fun k => (hW12.1 k).1) i).inter (hOpenIn W23 (fun k => (hW23.1 k).1) i)
    · obtain ⟨q, hq_same, hq_W12⟩ := hW12.2 p hp
      have hq_in12 : AtlasIn O1.OY O1.phiY W12 q :=
        ⟨q, h4oi_atlasSame_refl hAt1 ((hW12.1 q.1).2 hq_W12), hq_W12⟩
      exact ⟨q, hq_same, (hW12.1 q.1).2 hq_W12, hq_in12, hAtlasIn_same W23 p q hq_same (hW23.2 p hp)⟩
  have hIn13_12 : ∀ p, AtlasIn O1.OY O1.phiY W13 p → AtlasIn O1.OY O1.phiY W12 p := by
    rintro p ⟨q, hq_same, _, hq12, _⟩; exact hAtlasIn_same W12 q p (h4oi_atlasSame_symm hAt1 hq_same) hq12
  have hIn13_23 : ∀ p, AtlasIn O1.OY O1.phiY W13 p → AtlasIn O1.OY O1.phiY W23 p := by
    rintro p ⟨q, hq_same, _, _, hq23⟩; exact hAtlasIn_same W23 q p (h4oi_atlasSame_symm hAt1 hq_same) hq23
  refine ⟨hb12.trans hb23, W13, hW13_nbhd,
    fun p hp => ⟨(hWin12 p (hIn13_12 p hp)).1, (hWin23 p (hIn13_23 p hp)).2⟩,
    fun p q hp => (hWmap12 p q (hIn13_12 p hp)).trans (hWmap23 p q (hIn13_23 p hp)), ?_⟩
  intro i i2 j y y2 hy hy2 hin13 hsame hj1 hj3
  have hin12 := hIn13_12 (i, y) hin13; have hin23 := hIn13_23 (i, y) hin13
  obtain ⟨⟨i', y'⟩, hsame_i', hy'_V2⟩ := (hWin12 (i, y) hin12).2
  have hsame_i'i2 := h4oi_atlasSame_trans hAt1 (h4oi_atlasSame_symm hAt1 hsame_i') hsame
  have hmaps1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h1.Vsrc h1.f (i, y) (h1.f (i, y)) :=
    ⟨(i, y), h4oi_atlasSame_refl hAt1 ((hVsrc1.1 i).2 hy), hy, h4oi_atlasSame_refl hAt2 ((hAt2.2.1 _ j).2 hj1)⟩
  obtain ⟨p0, hp0_same, hp0_V2, hf2_same⟩ := (hWmap12 (i, y) (h1.f (i, y)) hin12).mp hmaps1
  have hf2_eq := h4oi_atlasSame_trans hAt2
    (hMap2.1 (i', y') p0 hy'_V2 hp0_V2 (h4oi_atlasSame_trans hAt1 (h4oi_atlasSame_symm hAt1 hsame_i') hp0_same))
    hf2_same
  have hj2 : AtlasInChart O2.OY (h2.f (i', y')) j :=
    (hAt2.2.2.2.2.2.2.1 _ _ j _ hf2_eq.1 (by simpa [opToCalibratedAffine, AtlasInChart, hf2_eq.2] using hj1)).1
  have h12 := hWus12 i i' j y y' hy hy'_V2 hin12 hsame_i' hj1 hj2
  have h23 := hWus23 i' i2 j y' y2 hy'_V2 hy2 (hAtlasIn_same W23 (i, y) (i', y') hsame_i' hin23) hsame_i'i2 hj2 hj3
  dsimp only [opToCalibratedAffine] at h12 h23 ⊢
  have hphi_eq : O1.phiY i i' y = y' := hsame_i'.2
  have hc_coc : O1.cY i' i2 y' * O1.cY i i' y = O1.cY i i2 y := by
    have h := hCo1.1.2.2 i i' i2 y hsame_i'.1 (by simpa [hphi_eq] using hsame_i'i2.1)
    simpa [hphi_eq] using h
  have ha_coc : O1.u1Shift i i2 y = O1.u1Shift i' i2 y' + (O1.cY i' i2 y')⁻¹ * O1.u1Shift i i' y := by
    have h := hTor1.2.2 i i' i2 y hsame_i'.1 (by simpa [hphi_eq] using hsame_i'i2.1)
    simpa [hphi_eq] using h
  have _ := (hPull3 i2 y2 j hy2 hj3).1
  refine ⟨by rw [← hc_coc, ← mul_assoc, h23.1, h12.1], ?_⟩
  calc (h3.unit i2 j y2)⁻¹ * O1.u1Shift i i2 y + h3.shift i2 j y2
      = ((h3.unit i2 j y2)⁻¹ * O1.u1Shift i' i2 y' + h3.shift i2 j y2) +
          (h3.unit i2 j y2 * O1.cY i' i2 y')⁻¹ * O1.u1Shift i i' y := by
        rw [ha_coc, mul_inv_rev, mul_comm (O1.cY i' i2 y')⁻¹]; ring
    _ = h2.shift i' j y' + (h2.unit i' j y')⁻¹ * O1.u1Shift i i' y := by rw [h23.2, h23.1]
    _ = h1.shift i j y := by rw [add_comm]; exact h12.2

private lemma h4oi_symp_cont2 {Lam : ℂ} {κ : Type} {O2 : IndependentOperatorTuple κ}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (j1 j2 : κ) :
    ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := by
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCo2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hp_c := h4oi_continuousOn_f1PhaseToContact.mono ((hO2.1.2.1 j1 j2).2.2.trans (hO2.2.2.2.2.1 j1).1)
  have hphi_c := (hAt2.2.2.2.1 j1 j2).continuousOn.comp hp_c (hO2.2.2.2.2.2.1 j1 j2).1
  have hc_c := (((hCo2.1.1 j1 j2).continuousOn.comp hp_c (hO2.2.2.2.2.2.1 j1 j2).1).inv₀ fun q hq => by
    have hm := (hCo2.1.2.2 j1 j2 j1 _ ((hO2.2.2.2.2.2.1 j1 j2).1 hq)
      (hAt2.2.2.2.2.1 j1 j2 ((hO2.2.2.2.2.2.1 j1 j2).1 hq))).trans
      (hCo2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 ((hO2.2.2.2.2.2.1 j1 j2).1 hq)))
    exact right_ne_zero_of_mul_eq_one hm).mul ((continuous_apply 0).comp continuous_snd).continuousOn
  exact h4oi_continuous_f1ContactToPhase.continuousOn.comp (hphi_c.prodMk hc_c) (fun _ _ => Set.mem_univ _)

private lemma h4oi_refl (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (c : OpPhysicalComparison ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c.affHom c.spin)
    (hModx2 : OpIsLocallyStandardModuleAtV2 O2 (c.affHom.base 0))
    (hCovTgt : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
      AtlasInChart O2.OY (O2.Q (c.affHom.base 0) ab1' ab2' z') j →
      ∀ t' : ℂ, t' ≠ 0 →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c.affHom.base 0) ab1' ab2' z') j) t' ∈ O2.UOp j)
    (hkOp : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c.affHom i j)
      (c.kOp i j) (opCompPhaseMap O1 c.affHom i j))
    (hTOp_an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c.affHom i1 i2 j1 j2) (c.TOp i1 i2 j1 j2))
    (hFMod_an : ∀ i j W_src W_tgt, OpCompModPair O1 O2 c.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c.FMod i j v)) :
    OpPhysicalHomEquivV2 O1 O2 c c := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hArr' := hArr
  rcases hArr' with ⟨_, _, _, _, hVsrc, hVtgt, hMapF, hMapFInv, hMapsFwd, _, hDiffUS, hPullUS, _, _⟩
  refine ⟨fun _ _ => f1ZOne, ⟨h4oi_aff_refl hO2 c.affHom c.spin hArr, rfl⟩, ?_⟩
  let W_op : ι → κ → Set F1PhasePt := fun i j =>
    {q ∈ opCompDtgt O1 O2 c.affHom i j |
      let y := atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact q)) i
      y ∈ c.affHom.Vsrc i ∧ AtlasInChart O2.OY (c.affHom.f (i, y)) j}
  have hW_op_OC : ∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) := fun i j => by
    have hO : IsOpen (W_op i j) := by
      rw [isOpen_iff_mem_nhds]; intro q hq
      have hsec : q ∈ f1ConicSector := (hO2.2.2.2.2.1 j).1 hq.1.1
      have hp_c := h4oi_continuousOn_f1PhaseToContact.continuousAt (h4oi_isOpen_f1ConicSector.mem_nhds hsec)
      have hy'0 : f1PhaseToContact q ∈ c.affHom.Vtgt j := hq.1.2.1
      obtain ⟨k1, hk1_ev, hk1_diff⟩ := hMapFInv.2 (j, f1PhaseToContact q) hy'0
      have hk1_0 := hk1_ev.self_of_nhds
      have hk1_i : atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact q)) k1 ∈ O1.OY k1 i :=
        (hAt1.2.2.2.2.2.2.1 k1 _ i _ (hAt1.2.2.2.2.1 _ k1 hk1_0)
          (by simpa [AtlasInChart, hAt1.2.2.2.2.2.1 _ k1 _ hk1_0] using hq.1.2.2.1)).1
      have hy_c_k1 : ContinuousAt (fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1) q :=
        ContinuousAt.comp (f := f1PhaseToContact) hk1_diff.continuousAt hp_c
      have hev_k1 := hp_c.eventually hk1_ev
      have hev_k1i := hy_c_k1.eventually ((hAt1.2.1 k1 i).1.mem_nhds hk1_i)
      have hev_in_i : ∀ᶠ z in 𝓝 q, AtlasInChart O1.OY (c.affHom.fInv (j, f1PhaseToContact z)) i := by
        filter_upwards [hev_k1, hev_k1i] with z h1 h2; exact (hAt1.2.2.2.2.2.2.1 _ k1 i _ h1 h2).1
      have hy_c : ContinuousAt (fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i) q := by
        have hev_eq : (fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i) =ᶠ[𝓝 q]
            (fun z => O1.phiY k1 i (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1)) := by
          filter_upwards [hev_k1, hev_k1i] with z h1 h2; exact (hAt1.2.2.2.2.2.2.1 _ k1 i _ h1 h2).2.symm
        exact (ContinuousAt.comp (f := fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) k1)
          (((hAt1.2.2.2.1 k1 i).differentiableAt ((hAt1.2.1 k1 i).1.mem_nhds hk1_i)).continuousAt)
          hy_c_k1).congr hev_eq.symm
      have hopen_dom : IsOpen {y | y ∈ c.affHom.Vsrc i ∧ AtlasInChart O2.OY (c.affHom.f (i, y)) j} := by
        rw [isOpen_iff_mem_nhds]; intro y hy
        obtain ⟨k, hk_ev, hk_diff⟩ := hMapF.2 (i, y) hy.1
        have hk0 := hk_ev.self_of_nhds
        have hkj : atlasCoord O2.phiY (c.affHom.f (i, y)) k ∈ O2.OY k j :=
          (hAt2.2.2.2.2.2.2.1 k _ j _ (hAt2.2.2.2.2.1 _ k hk0)
            (by simpa [AtlasInChart, hAt2.2.2.2.2.2.1 _ k _ hk0] using hy.2)).1
        filter_upwards [(hVsrc.1 i).1.mem_nhds hy.1, hk_ev,
          hk_diff.continuousAt.eventually ((hAt2.2.1 k j).1.mem_nhds hkj)] with y' h1 h2 h3
        exact ⟨h1, (hAt2.2.2.2.2.2.2.1 _ k j _ h2 h3).1⟩
      have hunit_c : ContinuousAt (fun z => c.affHom.unit i j
          (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i)) q :=
        ContinuousAt.comp (f := fun z => atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact z)) i)
          (((hDiffUS i j).1.differentiableAt (hopen_dom.mem_nhds ⟨hq.2.1, hq.2.2⟩)).continuousAt) hy_c
      have hpm_c : ContinuousAt (opCompPhaseMap O1 c.affHom i j) q :=
        h4oi_continuous_f1ContactToPhase.continuousAt.comp
          (hy_c.prodMk (hunit_c.mul ((continuous_apply 0).comp continuous_snd).continuousAt))
      filter_upwards [(hO2.1.1 j).1.mem_nhds hq.1.1, hp_c.preimage_mem_nhds ((hVtgt.1 j).1.mem_nhds hy'0),
        hev_in_i, hpm_c.preimage_mem_nhds ((hO1.1.1 i).1.mem_nhds hq.1.2.2.2),
        hy_c.preimage_mem_nhds (hopen_dom.mem_nhds ⟨hq.2.1, hq.2.2⟩)] with z h1 h2 h3 h4 h5
      exact ⟨⟨h1, h2, h3, h4⟩, h5.1, h5.2⟩
    have hC : f1IsConic (W_op i j) := fun q hq s hs => by
      have hp_sc := h4oi_f1PhaseToContact_smul q hs
      have hpm_sc : opCompPhaseMap O1 c.affHom i j (q.1, s • q.2) =
          ((opCompPhaseMap O1 c.affHom i j q).1, s • (opCompPhaseMap O1 c.affHom i j q).2) := by
        simp only [opCompPhaseMap, hp_sc, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, ← h4oi_f1ContactToPhase_smul]
      exact ⟨⟨(hO2.1.1 j).2 q hq.1.1 s hs, by simpa [hp_sc] using hq.1.2.1,
        by simpa [hp_sc] using hq.1.2.2.1, by rw [hpm_sc]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 s hs⟩,
        by simpa [hp_sc] using hq.2.1, by simpa [hp_sc] using hq.2.2⟩
    exact ⟨hO, hC⟩
  refine ⟨W_op, fun i j => ⟨(hW_op_OC i j).1, (hW_op_OC i j).2, fun _ hq => ⟨hq.1, hq.1⟩, fun _ _ => rfl⟩,
    ?_, ?_, ?_⟩
  · intro i j ab1 ab2 z ab1' ab2' z' t' ht'
    dsimp only; intro hin1 hin2 hVs _ hVt _ hmaps _
    let p := O1.Q 0 ab1 ab2 z; let p' := O2.Q (c.affHom.base 0) ab1' ab2' z'
    let y := atlasCoord O1.phiY p i; let y' := atlasCoord O2.phiY p' j
    obtain ⟨q0, hq0_s, hq0_V, hfInv_s⟩ := hMapsFwd p p' hmaps
    have hfInv_p := h4oi_atlasSame_trans hAt1
      (hMapFInv.1 (j, y') q0 hVt hq0_V (h4oi_atlasSame_trans hAt2
        ⟨hAt2.2.2.2.2.1 _ j hin2, hAt2.2.2.2.2.2.1 _ j _ hin2⟩ hq0_s)) hfInv_s
    have hin_i_inv : AtlasInChart O1.OY (c.affHom.fInv (j, y')) i :=
      (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv_p.1 (by simpa [AtlasInChart, hfInv_p.2] using hin1)).1
    have hy_eq : atlasCoord O1.phiY (c.affHom.fInv (j, y')) i = y :=
      (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv_p.1 (by simpa [AtlasInChart, hfInv_p.2] using hin1)).2.symm.trans
        (by simp [atlasCoord, hfInv_p.2, y])
    obtain ⟨p0, hp0_s, hp0_V, hf_s⟩ := hmaps
    have hf_p' := h4oi_atlasSame_trans hAt2
      (hMapF.1 (i, y) p0 hVs hp0_V (h4oi_atlasSame_trans hAt1
        ⟨hAt1.2.2.2.2.1 _ i hin1, hAt1.2.2.2.2.2.1 _ i _ hin1⟩ hp0_s)) hf_s
    have hin_j_f : AtlasInChart O2.OY (c.affHom.f (i, y)) j :=
      (hAt2.2.2.2.2.2.2.1 _ _ j _ hf_p'.1 (by simpa [AtlasInChart, hf_p'.2] using hin2)).1
    have hu_ne : c.affHom.unit i j y ≠ 0 := (hPullUS i y j hVs hin_j_f).1
    obtain ⟨Wsc1, hWsc1_nhds, _, hWsc1⟩ := hO1.2.2.2.2.2.2.2.2.1
    have hU1_mem : f1ContactToPhase y (c.affHom.unit i j y * t') ∈ O1.UOp i :=
      (hWsc1 0 (mem_of_mem_nhds hWsc1_nhds) ab1 ab2 z _ (mul_ne_zero hu_ne ht')).1 i hin1
    have hpc := h4oi_f1PhaseToContact_contactToPhase y' ht'
    refine ⟨⟨hCovTgt ab1' ab2' z' j hin2 t' ht',
      by rw [h4oi_f1PhaseToContact_contactToPhase _ ht']; exact hVt,
      by rw [h4oi_f1PhaseToContact_contactToPhase _ ht']; exact hin_i_inv, ?_⟩,
      by change atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i ∈ c.affHom.Vsrc i
         rw [hpc, hy_eq]; exact hVs,
      by change AtlasInChart O2.OY (c.affHom.f (i, atlasCoord O1.phiY
           (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i)) j
         rw [hpc, hy_eq]; exact hin_j_f⟩
    change f1ContactToPhase
      (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i)
      (c.affHom.unit i j (atlasCoord O1.phiY (c.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i) * t') ∈ O1.UOp i
    rw [hpc, hy_eq]; exact hU1_mem
  · intro i j
    have hO1_a := h4oi_f1ZIsAnalytic_one (hW_op_OC i j).1 (hW_op_OC i j).2
    have h1_adj := h4oi_f1ZAdjoint_one hF1 (hW_op_OC i j).1 (hW_op_OC i j).2
    refine ⟨hO1_a, ⟨hO1_a.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
      h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr (hW_op_OC i j).1 0 0 h1_adj (h4oi_f1ZEqOn_refl _ _))
        (h4oi_f1ZProd_one_left hF1 hO1_a),
      h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr (hW_op_OC i j).1 0 0 (h4oi_f1ZEqOn_refl _ _) h1_adj)
        (h4oi_f1ZProd_one_right hF1 hO1_a),
      fun V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps _ m A hA => by
        have hkA := (hkOp i j V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans fun _ hq => hq.1) hMaps).2.2.2.2.1 m A hA |>.1
        have h1kA : f1ZIsAnalytic m V_tgt (f1ZProd 0 m f1ZOne (c.kOp i j A)) := by
          simpa [zero_add] using h4oi_f1ZProd_analytic hF1 (h4oi_f1ZIsAnalytic_one hOt hCt) hkA
        exact h4oi_f1ZEqOn_symm (h4oi_f1ZEqOn_trans
          (h4oi_f1ZProd_congr hOt m 0 (h4oi_f1ZEqOn_refl _ _) (h4oi_f1ZEqOn_mono hSt h1_adj))
          (h4oi_f1ZEqOn_trans (h4oi_f1ZProd_one_right hF1 h1kA) (h4oi_f1ZProd_one_left hF1 hkA))),
      fun W_src W_tgt hP _ hWt d v hv => by
        have hfv := hFMod_an i j W_src W_tgt hP d v hv
        have hLift : OpModDomLiftsInto O2 (c.affHom.base 0) j (W_op i j) W_tgt :=
          ⟨(hW_op_OC i j).1, (hW_op_OC i j).2, fun _ hq => hq.1.1,
            hP.2.2.2.1, hP.2.2.2.2.1, fun pt' hpt' => (hP.2.2.2.2.2.1 hpt').1.1,
            fun pt' hpt' => ⟨(hP.2.2.2.2.2.1 hpt').1.2.1, (hWt hpt').2⟩⟩
        exact fun r pt hpt => (hModx2.2.2.2.2.2.2.1 j (W_op i j) W_tgt d _ hLift hfv r pt hpt).symm⟩
  · intro i1 i2 j1 j2
    let W_ov : Set F1PhasePt :=
      {q ∈ opCompDov O1 O2 c.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c.affHom i1 i2 j1 j2 |
        q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
    have hDov_a := hTOp_an i1 i2 j1 j2
    have hOWov : IsOpen W_ov := by
      have hEq : W_ov = opCompDov O1 O2 c.affHom i1 i2 j1 j2 ∩
          (W_op i1 j1 ∩ (O2.OOp j1 j2 ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (W_op i2 j2))) := by
        ext q; simp only [W_ov, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.1, h2, h1.1.1, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨⟨h1, h1⟩, h2, h3⟩⟩
      rw [hEq]
      exact hDov_a.2.1.inter
        ((hW_op_OC i1 j1).1.inter ((h4oi_symp_cont2 hO2 j1 j2).isOpen_inter_preimage (hO2.1.2.1 j1 j2).1 (hW_op_OC i2 j2).1))
    have hCWov : f1IsConic W_ov := fun q hq s hs =>
      ⟨⟨hDov_a.2.2.1 q hq.1.1 s hs, hDov_a.2.2.1 q hq.1.2 s hs⟩,
        (hW_op_OC i1 j1).2 q hq.2.1 s hs,
        by rw [h4oi_f1ContactSymplect_smul _ _ q hs]; exact (hW_op_OC i2 j2).2 _ hq.2.2 s hs⟩
    have hphi1 := (hO2.2.1 j1 j2 (W_op i2 j2) W_ov (hW_op_OC i2 j2).1 (hW_op_OC i2 j2).2
      (fun _ hz => hz.1.1) hOWov hCWov (fun _ hz => hz.1.1.1) (fun _ hz => hz.2.2)).2.1
    have hT_ov := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.1) hDov_a
    exact h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr hOWov 0 0 (h4oi_f1ZEqOn_refl _ _) hphi1)
      (h4oi_f1ZEqOn_trans (h4oi_f1ZProd_one_right hF1 hT_ov) (h4oi_f1ZEqOn_symm (h4oi_f1ZProd_one_left hF1 hT_ov)))

private lemma h4oi_symm (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (c1 c2 : OpPhysicalComparison ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c1.affHom c1.spin)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (hMod1 : OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0))
    (hkOp1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
      (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j))
    (hTOp1_an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c1.affHom i1 i2 j1 j2) (c1.TOp i1 i2 j1 j2))
    (hTOp2_an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c2.affHom i1 i2 j1 j2) (c2.TOp i1 i2 j1 j2))
    (hFMod1_an : ∀ i j W_src W_tgt, OpCompModPair O1 O2 c1.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c1.FMod i j v))
    (hFMod2_an : ∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v))
    (h12 : OpPhysicalHomEquivV2 O1 O2 c1 c2) :
    OpPhysicalHomEquivV2 O1 O2 c2 c1 := by
  rcases h12 with ⟨P, hAffEq, W_op, hW_op, hSky_op, hP_props, hTOp_eq⟩
  have hbase0 : c1.affHom.base 0 = c2.affHom.base 0 := hAffEq.1.1.eq_of_nhds
  refine ⟨fun i j => f1ZAdjoint 0 (P i j),
    ⟨h4oi_aff_symm hO1 c1.affHom c2.affHom c1.spin c2.spin hArr1 hArr2 hAffEq.1, hAffEq.2.symm⟩,
    W_op, fun i j => ⟨(hW_op i j).1, (hW_op i j).2.1, fun _ hq => ((hW_op i j).2.2.1 hq).symm,
      fun q hq => ((hW_op i j).2.2.2 q hq).symm⟩,
    fun i j ab1 ab2 z ab1' ab2' z' t' ht' => by
      dsimp only; intro hin1 hin2 hVs2 hVs1 hVt2 hVt1 hm2 hm1
      rw [← hbase0] at hin2 hVt2 hVt1 hm2 hm1 ⊢
      exact hSky_op i j ab1 ab2 z ab1' ab2' z' t' ht' hin1 hin2 hVs1 hVs2 hVt1 hVt2 hm1 hm2,
    ?_, ?_⟩
  · intro i j
    have hPa := (hP_props i j).1; have hP1 := (hP_props i j).2.1
    have hPL := (hP_props i j).2.2.1; have hPR := (hP_props i j).2.2.2.1
    have hPk := (hP_props i j).2.2.2.2.1; have hPF := (hP_props i j).2.2.2.2.2
    have hPA := h4oi_f1ZAdjoint_analytic hF1 hPa
    have hPAA := h4oi_f1ZAdjoint_invol hF1 hPa
    refine ⟨hPA, h4oi_f1FirstUnitClass_adj hF1 hPa hP1,
      h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr (hW_op i j).1 0 0 hPAA (h4oi_f1ZEqOn_refl _ _)) hPR,
      h4oi_f1ZEqOn_trans (h4oi_f1ZProd_congr (hW_op i j).1 0 0 (h4oi_f1ZEqOn_refl _ _) hPAA) hPL,
      fun V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps2 hMaps1 m A hA => ?_,
      fun W_src W_tgt hP2 hP1' hWt d v hv => ?_⟩
    · have hkeq := hPk V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps1 hMaps2 m A hA
      have hk1 := (hkOp1 i j V_src V_tgt hOs hCs hSs hOt hCt
        (hSt.trans fun _ hq => ((hW_op i j).2.2.1 hq).1) hMaps1).2.2.2.2.1 m A hA |>.1
      have hPV := h4oi_f1ZIsAnalytic_mono hOt hCt hSt hPa
      have hPAV := h4oi_f1ZIsAnalytic_mono hOt hCt hSt hPA
      intro d q hq; symm
      calc f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (P i j)) (c2.kOp i j A)) (f1ZAdjoint 0 (f1ZAdjoint 0 (P i j))) d q.1 q.2
          = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (P i j))
              (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j)))) (P i j) d q.1 q.2 :=
            h4oi_f1ZProd_congr hOt m 0 (h4oi_f1ZProd_congr hOt 0 m (h4oi_f1ZEqOn_refl _ _) hkeq)
              (h4oi_f1ZEqOn_mono hSt hPAA) d q hq
        _ = f1ZProd m 0 (f1ZProd m 0 (c1.kOp i j A) (f1ZAdjoint 0 (P i j))) (P i j) d q.1 q.2 :=
            h4oi_f1ZProd_congr hOt m 0 (fun r z hz => by
              have h0 : f1ZProd 0 m (f1ZAdjoint 0 (P i j))
                  (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))) r z.1 z.2 =
                  f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (P i j)) (f1ZProd 0 m (P i j) (c1.kOp i j A)))
                    (f1ZAdjoint 0 (P i j)) r z.1 z.2 := by
                simpa [zero_add, add_zero] using
                  (h4oi_f1ZProd_assoc hF1 hPAV (by simpa [zero_add] using h4oi_f1ZProd_analytic hF1 hPV hk1) hPAV r z hz).symm
              exact h0.trans (h4oi_f1ZProd_congr hOt m 0 (fun a b hb => by
                have h1 : f1ZProd 0 m (f1ZAdjoint 0 (P i j)) (f1ZProd 0 m (P i j) (c1.kOp i j A)) a b.1 b.2 =
                    f1ZProd 0 m (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) (c1.kOp i j A) a b.1 b.2 := by
                  simpa [zero_add] using (h4oi_f1ZProd_assoc hF1 hPAV hPV hk1 a b hb).symm
                exact (h1.trans (h4oi_f1ZProd_congr hOt 0 m (h4oi_f1ZEqOn_mono hSt hPL) (h4oi_f1ZEqOn_refl _ _) a b hb)).trans
                  (h4oi_f1ZProd_one_left hF1 hk1 a b hb)) (h4oi_f1ZEqOn_refl _ _) r z hz)) (h4oi_f1ZEqOn_refl _ _) d q hq
        _ = f1ZProd m 0 (c1.kOp i j A) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) d q.1 q.2 := by
            simpa [add_zero] using h4oi_f1ZProd_assoc hF1 hk1 hPAV hPV d q hq
        _ = f1ZProd m 0 (c1.kOp i j A) f1ZOne d q.1 q.2 :=
            h4oi_f1ZProd_congr hOt m 0 (h4oi_f1ZEqOn_refl _ _) (h4oi_f1ZEqOn_mono hSt hPL) d q hq
        _ = c1.kOp i j A d q.1 q.2 := h4oi_f1ZProd_one_right hF1 hk1 d q hq
    · have hWt' : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j)
            pt'.2 ∈ W_op i j} := fun pt' hpt' =>
        ⟨⟨(hWt hpt').1.2, (hWt hpt').1.1⟩, by simpa [hbase0] using (hWt hpt').2⟩
      have hFeq := hPF W_src W_tgt hP1' hP2 hWt' d v hv
      have hF1v := hFMod1_an i j W_src W_tgt hP1' d v hv
      have hF2v := hFMod2_an i j W_src W_tgt hP2 d v hv
      have hLift : OpModDomLiftsInto O2 (c1.affHom.base 0) j (W_op i j) W_tgt :=
        ⟨(hW_op i j).1, (hW_op i j).2.1, fun _ hq => ((hW_op i j).2.2.1 hq).1.1,
          hP1'.2.2.2.1, hP1'.2.2.2.2.1, fun pt' hpt' => (hP1'.2.2.2.2.2.1 hpt').1.1,
          fun pt' hpt' => ⟨(hP1'.2.2.2.2.2.1 hpt').1.2.1, (hWt' hpt').2⟩⟩
      rcases hMod1 with ⟨_, _, _, _, hActCong, hActAna, hActOne, hActProd, _⟩
      intro r pt hpt; rw [← hbase0]
      have s1 := hActCong j (W_op i j) W_tgt 0 d (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _ hLift
        hPA hPA hF2v (by simpa [zero_add] using hActAna j (W_op i j) W_tgt 0 d (P i j) _ hLift hPa hF1v)
        (fun _ _ _ => rfl) hFeq r pt hpt
      have s2 := (hActProd j (W_op i j) W_tgt 0 0 d (f1ZAdjoint 0 (P i j)) (P i j) _ hLift hPA hPa hF1v r pt hpt).symm
      have s3 := hActCong j (W_op i j) W_tgt 0 d _ f1ZOne _ _ hLift
        (h4oi_f1ZProd_analytic hF1 hPA hPa) (h4oi_f1ZIsAnalytic_one (hW_op i j).1 (hW_op i j).2.1)
        hF1v hF1v hPL (fun _ _ _ => rfl) r pt hpt
      exact (s1.trans (s2.trans (s3.trans (hActOne j (W_op i j) W_tgt d _ hLift hF1v r pt hpt)))).symm
  · intro i1 i2 j1 j2
    let W_ov : Set F1PhasePt :=
      {q ∈ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 |
        q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
    have hDov1_a := hTOp1_an i1 i2 j1 j2; have hDov2_a := hTOp2_an i1 i2 j1 j2
    have hOWov : IsOpen W_ov := by
      have hEq : W_ov = (opCompDov O1 O2 c2.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c1.affHom i1 i2 j1 j2) ∩
          (W_op i1 j1 ∩ (O2.OOp j1 j2 ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (W_op i2 j2))) := by
        ext q; simp only [W_ov, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.1.1, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [hEq]
      exact (hDov2_a.2.1.inter hDov1_a.2.1).inter
        ((hW_op i1 j1).1.inter ((h4oi_symp_cont2 hO2 j1 j2).isOpen_inter_preimage (hO2.1.2.1 j1 j2).1 (hW_op i2 j2).1))
    have hCWov : f1IsConic W_ov := fun q hq c hc =>
      ⟨⟨hDov2_a.2.2.1 q hq.1.1 c hc, hDov1_a.2.2.1 q hq.1.2 c hc⟩,
        (hW_op i1 j1).2.1 q hq.2.1 c hc,
        by rw [h4oi_f1ContactSymplect_smul _ _ q hc]; exact (hW_op i2 j2).2.1 _ hq.2.2 c hc⟩
    have hphi_j1j2 := hO2.2.1 j1 j2 (W_op i2 j2) W_ov (hW_op i2 j2).1 (hW_op i2 j2).2.1
      (fun _ hz => ((hW_op i2 j2).2.2.1 hz).1.1) hOWov hCWov (fun _ hz => hz.1.1.1) (fun _ hz => hz.2.2)
    have hT1_a := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.2) hDov1_a
    have hT2_a := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.1) hDov2_a
    have hP1_a := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.2.1) (hP_props i1 j1).1
    have hP1A_a := h4oi_f1ZAdjoint_analytic hF1 hP1_a
    have hP2_a := (hP_props i2 j2).1; have hP2A_a := h4oi_f1ZAdjoint_analytic hF1 hP2_a
    have hphiP2 := (hphi_j1j2.2.2.2.2.1 0 (P i2 j2) hP2_a).1
    have hphiP2A := (hphi_j1j2.2.2.2.2.1 0 (f1ZAdjoint 0 (P i2 j2)) hP2A_a).1
    have hphiP2_R : f1ZEqOn W_ov (f1ZProd 0 0 (O2.phiOp j1 j2 (P i2 j2))
        (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2)))) f1ZOne :=
      h4oi_f1ZEqOn_trans (h4oi_f1ZEqOn_symm (hphi_j1j2.2.2.2.2.2.1 0 0 _ _ hP2_a hP2A_a))
        (h4oi_f1ZEqOn_trans (hphi_j1j2.1 _ _ (hP_props i2 j2).2.2.2.1) hphi_j1j2.2.1)
    have hTeq_ov : f1ZEqOn W_ov (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
        (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)) :=
      fun d q hq => hTOp_eq i1 i2 j1 j2 d q ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, hq.2.2⟩
    change f1ZEqOn W_ov _ _
    intro d q hq
    calc f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2))) d q.1 q.2
        = f1ZProd 0 0 f1ZOne (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2)))) d q.1 q.2 :=
          (h4oi_f1ZProd_one_left hF1 (h4oi_f1ZProd_analytic hF1 hT1_a hphiP2A) d q hq).symm
      _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (P i1 j1)) (P i1 j1))
            (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2)))) d q.1 q.2 :=
          h4oi_f1ZProd_congr hOWov 0 0 (fun r z hz => ((hP_props i1 j1).2.2.1 r z hz.2.1).symm)
            (h4oi_f1ZEqOn_refl _ _) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 (P i1 j1))
            (f1ZProd 0 0 (P i1 j1) (f1ZProd 0 0 (c1.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZAdjoint 0 (P i2 j2))))) d q.1 q.2 :=
          h4oi_f1ZProd_assoc hF1 hP1A_a hP1_a (h4oi_f1ZProd_analytic hF1 hT1_a hphiP2A) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 (P i1 j1)) (c2.TOp i1 i2 j1 j2) d q.1 q.2 :=
          h4oi_f1ZProd_congr hOWov 0 0 (h4oi_f1ZEqOn_refl _ _) (fun r z hz =>
            ((h4oi_f1ZProd_assoc hF1 hP1_a hT1_a hphiP2A r z hz).symm.trans
              (h4oi_f1ZProd_congr hOWov 0 0 (h4oi_f1ZEqOn_symm hTeq_ov) (h4oi_f1ZEqOn_refl _ _) r z hz)).trans
              ((h4oi_f1ZProd_assoc hF1 hT2_a hphiP2 hphiP2A r z hz).trans
                ((h4oi_f1ZProd_congr hOWov 0 0 (h4oi_f1ZEqOn_refl _ _) hphiP2_R r z hz).trans
                  (h4oi_f1ZProd_one_right hF1 hT2_a r z hz)))) d q hq

private lemma h4oi_trans (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (c1 c2 c3 : OpPhysicalComparison ι κ)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c1.affHom c1.spin)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c2.affHom c2.spin)
    (hArr3 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho2 E2 phi2 psi2 c3.affHom c3.spin)
    (hMod1 : OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0))
    (hCovSrc2 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ c2.affHom.Vsrc i)
    (hCovTgt2 : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : κ),
      AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) ab1' ab2' z') j →
      atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) ab1' ab2' z') j ∈ c2.affHom.Vtgt j ∧
      ∀ t' : ℂ, t' ≠ 0 →
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) ab1' ab2' z') j) t' ∈ O2.UOp j)
    (hkOp1 : ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 c1.affHom i j)
      (c1.kOp i j) (opCompPhaseMap O1 c1.affHom i j))
    (hTOp1_an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c1.affHom i1 i2 j1 j2) (c1.TOp i1 i2 j1 j2))
    (hTOp2_an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c2.affHom i1 i2 j1 j2) (c2.TOp i1 i2 j1 j2))
    (hTOp3_an : ∀ i1 i2 j1 j2, f1ZIsAnalytic 0 (opCompDov O1 O2 c3.affHom i1 i2 j1 j2) (c3.TOp i1 i2 j1 j2))
    (hFMod1_an : ∀ i j W_src W_tgt, OpCompModPair O1 O2 c1.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c1.FMod i j v))
    (hFMod2_an : ∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v))
    (h12 : OpPhysicalHomEquivV2 O1 O2 c1 c2) (h23 : OpPhysicalHomEquivV2 O1 O2 c2 c3) :
    OpPhysicalHomEquivV2 O1 O2 c1 c3 := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCo2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  rcases h12 with ⟨P12, hAff12, W12, hW12, hSky12, hP12, hT12⟩
  rcases h23 with ⟨P23, hAff23, W23, hW23, hSky23, hP23, hT23⟩
  have hArr2' := hArr2
  rcases hArr2' with ⟨_, _, _, _, _, _, hMapF2, hMapFInv2, hMapsFwd2, _, _, hPullUS2, _, _⟩
  have hb12 : c1.affHom.base 0 = c2.affHom.base 0 := hAff12.1.1.eq_of_nhds
  let W13 : ι → κ → Set F1PhasePt := fun i j => W12 i j ∩ W23 i j
  refine ⟨fun i j => f1ZProd 0 0 (P23 i j) (P12 i j),
    ⟨h4oi_aff_trans hO1 hO2 c1.affHom c2.affHom c3.affHom c1.spin c2.spin c3.spin
      hArr1 hArr2 hArr3 hAff12.1 hAff23.1, hAff12.2.trans hAff23.2⟩,
    W13, fun i j => ⟨(hW12 i j).1.inter (hW23 i j).1,
      fun q hq s hs => ⟨(hW12 i j).2.1 q hq.1 s hs, (hW23 i j).2.1 q hq.2 s hs⟩,
      fun _ hq => ⟨((hW12 i j).2.2.1 hq.1).1, ((hW23 i j).2.2.1 hq.2).2⟩,
      fun q hq => ((hW12 i j).2.2.2 q hq.1).trans ((hW23 i j).2.2.2 q hq.2)⟩,
    ?_, ?_, ?_⟩
  · intro i j ab1 ab2 z ab1' ab2' z' t' ht'
    dsimp only; intro hin1 hin2 hVs1 hVs3 hVt1 hVt3 hm1 hm3
    have hVs2 := hCovSrc2 ab1 ab2 z i hin1
    have hVt2 : atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) ab1' ab2' z') j ∈ c2.affHom.Vtgt j := by
      rw [hb12] at hin2 ⊢; exact (hCovTgt2 ab1' ab2' z' j hin2).1
    rcases hAff12.1 with ⟨_, Waff12, hWaff12, _, hWmap12, _⟩
    have hm2 := (hWmap12 (O1.Q 0 ab1 ab2 z) (O2.Q (c1.affHom.base 0) ab1' ab2' z')
      (hWaff12.2 _ ⟨ab1, ab2, z, rfl⟩)).mp hm1
    refine ⟨hSky12 i j ab1 ab2 z ab1' ab2' z' t' ht' hin1 hin2 hVs1 hVs2 hVt1 hVt2 hm1 hm2, ?_⟩
    rw [hb12] at hin2 hVt2 hVt3 hm2 hm3 ⊢
    exact hSky23 i j ab1 ab2 z ab1' ab2' z' t' ht' hin1 hin2 hVs2 hVs3 hVt2 hVt3 hm2 hm3
  · intro i j
    have hO13 := (hW12 i j).1.inter (hW23 i j).1
    have hC13 : f1IsConic (W13 i j) := fun q hq s hs => ⟨(hW12 i j).2.1 q hq.1 s hs, (hW23 i j).2.1 q hq.2 s hs⟩
    have hP12a := h4oi_f1ZIsAnalytic_mono hO13 hC13 Set.inter_subset_left (hP12 i j).1
    have hP23a := h4oi_f1ZIsAnalytic_mono hO13 hC13 Set.inter_subset_right (hP23 i j).1
    have hP12_1 : f1FirstUnitClass (W13 i j) (P12 i j) :=
      h4oi_f1FirstUnitClass_mono Set.inter_subset_left (hP12 i j).2.1
    have hP23_1 : f1FirstUnitClass (W13 i j) (P23 i j) :=
      h4oi_f1FirstUnitClass_mono Set.inter_subset_right (hP23 i j).2.1
    have hU := h4oi_f1ZProd_unitary hF1 hO13 hP23a hP12a
      (h4oi_f1ZEqOn_mono Set.inter_subset_right (hP23 i j).2.2.1)
      (h4oi_f1ZEqOn_mono Set.inter_subset_right (hP23 i j).2.2.2.1)
      (h4oi_f1ZEqOn_mono Set.inter_subset_left (hP12 i j).2.2.1)
      (h4oi_f1ZEqOn_mono Set.inter_subset_left (hP12 i j).2.2.2.1)
    refine ⟨h4oi_f1ZProd_analytic hF1 hP23a hP12a, h4oi_f1FirstUnitClass_prod hP23_1 hP12_1, hU.1, hU.2, ?_, ?_⟩
    · intro V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps1 hMaps3 m A hA
      have hMaps2 : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) V_tgt V_src := fun q hq => by
        rw [← (hW12 i j).2.2.2 q (hSt hq).1]; exact hMaps1 hq
      have h12' := (hP12 i j).2.2.2.2.1 V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans Set.inter_subset_left) hMaps1 hMaps2 m A hA
      have h23' := (hP23 i j).2.2.2.2.1 V_src V_tgt hOs hCs hSs hOt hCt (hSt.trans Set.inter_subset_right) hMaps2 hMaps3 m A hA
      have hk1 := (hkOp1 i j V_src V_tgt hOs hCs hSs hOt hCt
        (hSt.trans fun _ hz => ((hW12 i j).2.2.1 hz.1).1) hMaps1).2.2.2.2.1 m A hA |>.1
      have hcomp := h4oi_f1ZAd_comp hF1 hOt (h4oi_f1ZIsAnalytic_mono hOt hCt hSt hP23a)
        (h4oi_f1ZIsAnalytic_mono hOt hCt hSt hP12a) hk1
      exact h4oi_f1ZEqOn_trans h23' (h4oi_f1ZEqOn_trans
        (h4oi_f1ZProd_congr hOt m 0 (h4oi_f1ZProd_congr hOt 0 m (h4oi_f1ZEqOn_refl _ _) h12') (h4oi_f1ZEqOn_refl _ _))
        (h4oi_f1ZEqOn_symm hcomp))
    · intro W_src W_tgt hPair1 hPair3 hWt d v hv
      rcases hAff12.1 with ⟨_, Waff12, hWaff12, _, hWmap12, _⟩
      have hPair2 : OpCompModPair O1 O2 c2.affHom i j W_src W_tgt := by
        have hDsrc_sub : W_src ⊆ opCompModDsrcV2 O1 O2 c2.affHom i j := fun pt hpt => by
          have h1 := hPair1.2.2.1 hpt
          obtain ⟨q', hq't, hmaps1⟩ := h1.2
          let p := O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1
          let p' := O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q'
          have hmaps2 := (hWmap12 p p' (hWaff12.2 p ⟨_, _, _, rfl⟩)).mp hmaps1
          have hin1 : AtlasInChart O1.OY p i := h1.1.2.1
          have hin2 : AtlasInChart O2.OY p' j := hq't.2.1
          have hVs2 := hCovSrc2 _ _ _ i hin1
          have hVt2 : atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j := by
            dsimp only [p'] at hin2 ⊢; rw [hb12] at hin2 ⊢; exact (hCovTgt2 _ _ _ j hin2).1
          have ⟨p0, hp0_s, hp0_V, hf2_s⟩ := hmaps2
          have hf2_p' := h4oi_atlasSame_trans hAt2
            (hMapF2.1 (i, atlasCoord O1.phiY p i) p0 hVs2 hp0_V (h4oi_atlasSame_trans hAt1
              (show AtlasSame O1.OY O1.phiY (i, atlasCoord O1.phiY p i) p from
                ⟨hAt1.2.2.2.2.1 _ i hin1, hAt1.2.2.2.2.2.1 _ i _ hin1⟩) hp0_s)) hf2_s
          have hin_f2 : AtlasInChart O2.OY (c2.affHom.f (i, atlasCoord O1.phiY p i)) j :=
            (hAt2.2.2.2.2.2.2.1 _ _ j _ hf2_p'.1 (by simpa [AtlasInChart, hf2_p'.2] using hin2)).1
          have hf2_eq : atlasCoord O2.phiY (c2.affHom.f (i, atlasCoord O1.phiY p i)) j =
              atlasCoord O2.phiY p' j :=
            (hAt2.2.2.2.2.2.2.1 _ _ j _ hf2_p'.1 (by simpa [AtlasInChart, hf2_p'.2] using hin2)).2.symm.trans
              (by dsimp only [atlasCoord] at hf2_p' ⊢; rw [hf2_p'.2])
          obtain ⟨q0, hq0_s, hq0_V, hfInv2_s⟩ := hMapsFwd2 p p' hmaps2
          have hfInv2_p := h4oi_atlasSame_trans hAt1
            (hMapFInv2.1 (j, atlasCoord O2.phiY p' j) q0 hVt2 hq0_V (h4oi_atlasSame_trans hAt2
              (show AtlasSame O2.OY O2.phiY (j, atlasCoord O2.phiY p' j) p' from
                ⟨hAt2.2.2.2.2.1 _ j hin2, hAt2.2.2.2.2.2.1 _ j _ hin2⟩) hq0_s)) hfInv2_s
          have hin_fInv2 : AtlasInChart O1.OY (c2.affHom.fInv (j, atlasCoord O2.phiY p' j)) i :=
            (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv2_p.1 (by simpa [AtlasInChart, hfInv2_p.2] using hin1)).1
          have hfInv2_eq : atlasCoord O1.phiY (c2.affHom.fInv (j, atlasCoord O2.phiY p' j)) i =
              atlasCoord O1.phiY p i :=
            (hAt1.2.2.2.2.2.2.1 _ _ i _ hfInv2_p.1 (by simpa [AtlasInChart, hfInv2_p.2] using hin1)).2.symm.trans
              (by dsimp only [atlasCoord] at hfInv2_p ⊢; rw [hfInv2_p.2])
          have hu2_ne : c2.affHom.unit i j (atlasCoord O1.phiY p i) ≠ 0 := (hPullUS2 i _ j hVs2 hin_f2).1
          have ht_ne : pt.2 ≠ 0 := (hPair1.2.1 pt hpt).1
          obtain ⟨Wsc1, hWsc1_nhds, _, hWsc1⟩ := hO1.2.2.2.2.2.2.2.2.1
          have hdt_any : ∀ t' : ℂ, t' ≠ 0 →
              f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ opCompDtgt O1 O2 c2.affHom i j := fun t' ht' => by
            have hpc := h4oi_f1PhaseToContact_contactToPhase (atlasCoord O2.phiY p' j) ht'
            refine ⟨by dsimp only [p'] at hin2 ⊢; rw [hb12] at hin2 ⊢; exact (hCovTgt2 _ _ _ j hin2).2 t' ht',
              by simpa [hpc] using hVt2, by simpa [hpc] using hin_fInv2, ?_⟩
            change f1ContactToPhase
              (atlasCoord O1.phiY (c2.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY p' j) t'))) i)
              (c2.affHom.unit i j (atlasCoord O1.phiY (c2.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY p' j) t'))) i) * t') ∈ O1.UOp i
            rw [hpc, hfInv2_eq]
            exact (hWsc1 0 (mem_of_mem_nhds hWsc1_nhds) _ _ _ _ (mul_ne_zero hu2_ne ht')).1 i hin1
          refine ⟨⟨h1.1.1, hin1, hVs2, hin_f2, ?_⟩, q', ?_, by simpa [opToCalibratedAffine, p', hb12] using hmaps2⟩
          · rw [hf2_eq]; exact hdt_any _ (mul_ne_zero (inv_ne_zero hu2_ne) ht_ne)
          · exact ⟨by simpa [hb12] using hq't.1, by simpa [p', hb12] using hin2,
              by simpa [p', hb12] using hdt_any pt.2 ht_ne⟩
        have hDtgt_sub : W_tgt ⊆ opCompModDtgtV2 O1 O2 c2.affHom i j := fun pt' hpt' => by
          have h1 := hPair1.2.2.2.2.2.1 hpt'
          obtain ⟨q, hqs, hmaps1⟩ := hPair1.2.2.2.2.2.2 pt' hpt'
          have hmaps2 := (hWmap12 _ _ (hWaff12.2 _ ⟨_, _, _, rfl⟩)).mp hmaps1
          exact ⟨⟨by simpa [hb12] using h1.1.1, by simpa [hb12] using h1.1.2.1,
            by simpa [hb12] using ((hW12 i j).2.2.1 (hWt hpt').2.1).2⟩,
            q, (hDsrc_sub hqs).1, by simpa [opToCalibratedAffine, hb12] using hmaps2⟩
        refine ⟨hPair1.1, hPair1.2.1, hDsrc_sub, hPair1.2.2.2.1, hPair1.2.2.2.2.1, hDtgt_sub, fun pt' hpt' => ?_⟩
        obtain ⟨q, hqs, hmaps1⟩ := hPair1.2.2.2.2.2.2 pt' hpt'
        exact ⟨q, hqs, by simpa [opToCalibratedAffine, hb12] using (hWmap12 _ _ (hWaff12.2 _ ⟨_, _, _, rfl⟩)).mp hmaps1⟩
      have hWt12 : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j)
            pt'.2 ∈ W12 i j} := fun pt' hpt' => ⟨⟨(hWt hpt').1.1, hPair2.2.2.2.2.2.1 hpt'⟩, (hWt hpt').2.1⟩
      have hWt23 : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c2.affHom i j ∩ opCompModDtgtV2 O1 O2 c3.affHom i j |
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j)
            pt'.2 ∈ W23 i j} := fun pt' hpt' =>
        ⟨⟨hPair2.2.2.2.2.2.1 hpt', (hWt hpt').1.2⟩, by simpa [hb12] using (hWt hpt').2.2⟩
      have hF12 := (hP12 i j).2.2.2.2.2 W_src W_tgt hPair1 hPair2 hWt12 d v hv
      have hF23 := (hP23 i j).2.2.2.2.2 W_src W_tgt hPair2 hPair3 hWt23 d v hv
      have hF1v := hFMod1_an i j W_src W_tgt hPair1 d v hv
      have hF2v := hFMod2_an i j W_src W_tgt hPair2 d v hv
      have hLift : OpModDomLiftsInto O2 (c1.affHom.base 0) j (W13 i j) W_tgt :=
        ⟨hO13, hC13, fun _ hq => ((hW12 i j).2.2.1 hq.1).1.1,
          hPair1.2.2.2.1, hPair1.2.2.2.2.1, fun pt' hpt' => (hPair1.2.2.2.2.2.1 hpt').1.1,
          fun pt' hpt' => ⟨(hPair1.2.2.2.2.2.1 hpt').1.2.1, (hWt hpt').2⟩⟩
      rcases hMod1 with ⟨_, _, _, _, hActCong, hActAna, _, hActProd, _⟩
      intro r pt hpt
      have s1 := hF23 r pt hpt; rw [← hb12] at s1
      have s2 := hActCong j (W13 i j) W_tgt 0 d (P23 i j) (P23 i j) _ _ hLift hP23a hP23a
        hF2v (by simpa [zero_add] using hActAna j (W13 i j) W_tgt 0 d (P12 i j) _ hLift hP12a hF1v)
        (fun _ _ _ => rfl) hF12 r pt hpt
      have s3 := (hActProd j (W13 i j) W_tgt 0 0 d (P23 i j) (P12 i j) _ hLift hP23a hP12a hF1v r pt hpt).symm
      exact s1.trans (s2.trans s3)
  · intro i1 i2 j1 j2
    let W_ov : Set F1PhasePt :=
      {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c3.affHom i1 i2 j1 j2 |
        q ∈ W13 i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W13 i2 j2}
    have hDov1_a := hTOp1_an i1 i2 j1 j2; have hDov2_a := hTOp2_an i1 i2 j1 j2; have hDov3_a := hTOp3_an i1 i2 j1 j2
    have hOWov : IsOpen W_ov := by
      have hEq : W_ov = (opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c3.affHom i1 i2 j1 j2) ∩
          (W13 i1 j1 ∩ (O2.OOp j1 j2 ∩ (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' (W13 i2 j2))) := by
        ext q; simp only [W_ov, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.1.1, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [hEq]
      exact (hDov1_a.2.1.inter hDov3_a.2.1).inter
        (((hW12 i1 j1).1.inter (hW23 i1 j1).1).inter
          ((h4oi_symp_cont2 hO2 j1 j2).isOpen_inter_preimage (hO2.1.2.1 j1 j2).1 ((hW12 i2 j2).1.inter (hW23 i2 j2).1)))
    have hCWov : f1IsConic W_ov := fun q hq c hc =>
      ⟨⟨hDov1_a.2.2.1 q hq.1.1 c hc, hDov3_a.2.2.1 q hq.1.2 c hc⟩,
        ⟨(hW12 i1 j1).2.1 q hq.2.1.1 c hc, (hW23 i1 j1).2.1 q hq.2.1.2 c hc⟩,
        by rw [h4oi_f1ContactSymplect_smul _ _ q hc]
           exact ⟨(hW12 i2 j2).2.1 _ hq.2.2.1 c hc, (hW23 i2 j2).2.1 _ hq.2.2.2 c hc⟩⟩
    have hWov_in2 : W_ov ⊆ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 := fun q hq => by
      have hd1 := ((hW12 i1 j1).2.2.1 hq.2.1.1).2; have hd2 := ((hW12 i2 j2).2.2.1 hq.2.2.1).2
      have hsec := ((hO2.1.2.1 j1 j2).2.2.trans (hO2.2.2.2.2.1 j1).1) hq.1.1.1
      have hcz : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
        have hm := (hCo2.1.2.2 j1 j2 j1 _ ((hO2.2.2.2.2.2.1 j1 j2).1 hq.1.1.1)
          (hAt2.2.2.2.2.1 j1 j2 ((hO2.2.2.2.2.2.1 j1 j2).1 hq.1.1.1))).trans
          (hCo2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 ((hO2.2.2.2.2.2.1 j1 j2).1 hq.1.1.1)))
        exact right_ne_zero_of_mul_eq_one hm
      have hpc2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          O2.phiY j1 j2 (f1PhaseToContact q) :=
        h4oi_f1PhaseToContact_contactToPhase (O2.phiY j1 j2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcz) hsec)
      exact ⟨hq.1.1.1, hd1.2.1, by simpa [hpc2] using hd2.2.1, hd1.2.2.1, by simpa [hpc2] using hd2.2.2.1,
        by rw [← (hW12 i1 j1).2.2.2 q hq.2.1.1]; exact hq.1.1.2.2.2.2.2.1, hd2.2.2.2⟩
    have hphi_j1j2 := hO2.2.1 j1 j2 (W13 i2 j2) W_ov ((hW12 i2 j2).1.inter (hW23 i2 j2).1)
      (fun q hq s hs => ⟨(hW12 i2 j2).2.1 q hq.1 s hs, (hW23 i2 j2).2.1 q hq.2 s hs⟩)
      (fun _ hz => ((hW12 i2 j2).2.2.1 hz.1).1.1) hOWov hCWov (fun _ hz => hz.1.1.1) (fun _ hz => hz.2.2)
    have hP12_2 := h4oi_f1ZIsAnalytic_mono ((hW12 i2 j2).1.inter (hW23 i2 j2).1)
      (fun q hq s hs => ⟨(hW12 i2 j2).2.1 q hq.1 s hs, (hW23 i2 j2).2.1 q hq.2 s hs⟩)
      Set.inter_subset_left (hP12 i2 j2).1
    have hP23_2 := h4oi_f1ZIsAnalytic_mono ((hW12 i2 j2).1.inter (hW23 i2 j2).1)
      (fun q hq s hs => ⟨(hW12 i2 j2).2.1 q hq.1 s hs, (hW23 i2 j2).2.1 q hq.2 s hs⟩)
      Set.inter_subset_right (hP23 i2 j2).1
    have hT1_a := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.1) hDov1_a
    have hT2_a := h4oi_f1ZIsAnalytic_mono hOWov hCWov hWov_in2 hDov2_a
    have hT3_a := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.1.2) hDov3_a
    have hP12_1 := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.2.1.1) (hP12 i1 j1).1
    have hP23_1 := h4oi_f1ZIsAnalytic_mono hOWov hCWov (fun _ hz => hz.2.1.2) (hP23 i1 j1).1
    have hphiP12 := (hphi_j1j2.2.2.2.2.1 0 _ hP12_2).1
    have hphiP23 := (hphi_j1j2.2.2.2.2.1 0 _ hP23_2).1
    change f1ZEqOn W_ov _ _
    intro d q hq
    calc f1ZProd 0 0 (c3.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (f1ZProd 0 0 (P23 i2 j2) (P12 i2 j2))) d q.1 q.2
        = f1ZProd 0 0 (c3.TOp i1 i2 j1 j2)
            (f1ZProd 0 0 (O2.phiOp j1 j2 (P23 i2 j2)) (O2.phiOp j1 j2 (P12 i2 j2))) d q.1 q.2 :=
          h4oi_f1ZProd_congr hOWov 0 0 (h4oi_f1ZEqOn_refl _ _) (hphi_j1j2.2.2.2.2.2.1 0 0 _ _ hP23_2 hP12_2) d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (c3.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P23 i2 j2)))
            (O2.phiOp j1 j2 (P12 i2 j2)) d q.1 q.2 :=
          (h4oi_f1ZProd_assoc hF1 hT3_a hphiP23 hphiP12 d q hq).symm
      _ = f1ZProd 0 0 (f1ZProd 0 0 (P23 i1 j1) (c2.TOp i1 i2 j1 j2)) (O2.phiOp j1 j2 (P12 i2 j2)) d q.1 q.2 :=
          h4oi_f1ZProd_congr hOWov 0 0 (fun r z hz => hT23 i1 i2 j1 j2 r z ⟨⟨hWov_in2 hz, hz.1.2⟩, hz.2.1.2, hz.2.2.2⟩)
            (h4oi_f1ZEqOn_refl _ _) d q hq
      _ = f1ZProd 0 0 (P23 i1 j1) (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P12 i2 j2))) d q.1 q.2 :=
          h4oi_f1ZProd_assoc hF1 hP23_1 hT2_a hphiP12 d q hq
      _ = f1ZProd 0 0 (P23 i1 j1) (f1ZProd 0 0 (P12 i1 j1) (c1.TOp i1 i2 j1 j2)) d q.1 q.2 :=
          h4oi_f1ZProd_congr hOWov 0 0 (h4oi_f1ZEqOn_refl _ _)
            (fun r z hz => hT12 i1 i2 j1 j2 r z ⟨⟨hz.1.1, hWov_in2 hz⟩, hz.2.1.1, hz.2.2.1⟩) d q hq
      _ = f1ZProd 0 0 (f1ZProd 0 0 (P23 i1 j1) (P12 i1 j1)) (c1.TOp i1 i2 j1 j2) d q.1 q.2 :=
          (h4oi_f1ZProd_assoc hF1 hP23_1 hP12_1 hT1_a d q hq).symm

/-! ### 6. Main Theorem Assembly -/

theorem S_h_4c2c_rooted_op_intertwiner_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2c_rooted_op_intertwiner_v1 :=
  ⟨fun c1 c2 hO1 hO2 hA1 hA2 hC1 hk1 hk2 hT1 hT2 hEq =>
      h4oi_clause1 hF1 hC2a c1 c2 hO1 hO2 hA1 hA2 hC1 hk1 hk2 hT1 hT2 hEq,
   fun c1 c2 P P' hO1 hO2 hA1 hk1 hP hP' =>
      h4oi_counit_unique hC2a c1 c2 P P' hO1 hO2 hA1 hk1 hP hP',
   ⟨fun c hO1 hO2 hA hM hC hk hT hF => h4oi_refl hF1 c hO1 hO2 hA hM hC hk hT hF,
    fun c1 c2 hO1 hO2 hA1 hA2 hM1 hk1 hT1 hT2 hF1' hF2' h12 =>
      h4oi_symm hF1 c1 c2 hO1 hO2 hA1 hA2 hM1 hk1 hT1 hT2 hF1' hF2' h12,
    fun c1 c2 c3 hO1 hO2 hA1 hA2 hA3 hM1 hCs2 hCt2 hk1 hT1 hT2 hT3 hF1' hF2' h12 h23 =>
      h4oi_trans hF1 c1 c2 c3 hO1 hO2 hA1 hA2 hA3 hM1 hCs2 hCt2 hk1 hT1 hT2 hT3 hF1' hF2' h12 h23⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
