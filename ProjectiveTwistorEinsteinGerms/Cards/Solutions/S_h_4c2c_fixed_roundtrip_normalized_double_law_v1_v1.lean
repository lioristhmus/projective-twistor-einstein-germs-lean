module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_normalized_double_law_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

private lemma h4c2cUnitSquare_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2cUnitSquare_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4c2cUnitSquare_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2cUnitSquare_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma h4c2cUnitSquare_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private lemma h4c2cUnitSquare_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    refine ⟨analyticOnNhd_const, fun q _ c hc => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr]
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    have hEq : f1ToDrop 0 f1ZOne r q.1 q.2 = if r = 0 then (1 : ℂ) else 0 := by
      simp [f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity

private lemma h4c2cUnitSquare_f1DY_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2cUnitSquare_f1DP_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2cUnitSquare_iter_congr {U : Set F1PhasePt} (op : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hop : ∀ f g, (∀ q ∈ U, f q = g q) → ∀ q ∈ U, op f q = op g q)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, op^[n] f q = op^[n] g q := by
  induction n with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    simp only [Function.iterate_succ_apply']
    exact hop _ _ ih q hq

private lemma h4c2cUnitSquare_f1IterY_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
  refine h4c2cUnitSquare_iter_congr (f1DY 2) (fun _ _ h => h4c2cUnitSquare_f1DY_congr hU 2 h) (α 2) ?_
  refine h4c2cUnitSquare_iter_congr (f1DY 1) (fun _ _ h => h4c2cUnitSquare_f1DY_congr hU 1 h) (α 1) ?_
  exact h4c2cUnitSquare_iter_congr (f1DY 0) (fun _ _ h => h4c2cUnitSquare_f1DY_congr hU 0 h) (α 0) hfg

private lemma h4c2cUnitSquare_f1IterP_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
  refine h4c2cUnitSquare_iter_congr (f1DP 2) (fun _ _ h => h4c2cUnitSquare_f1DP_congr hU 2 h) (α 2) ?_
  refine h4c2cUnitSquare_iter_congr (f1DP 1) (fun _ _ h => h4c2cUnitSquare_f1DP_congr hU 1 h) (α 1) ?_
  exact h4c2cUnitSquare_iter_congr (f1DP 0) (fun _ _ h => h4c2cUnitSquare_f1DP_congr hU 0 h) (α 0) hfg

private lemma h4c2cUnitSquare_f1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 := h4c2cUnitSquare_f1IterP_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop m P1) r) (g := f1Piece (f1ToDrop m P2) r)
      (fun z hz => hP (m - r) z hz) q hq
    have h2 := h4c2cUnitSquare_f1IterY_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop n Q1) s) (g := f1Piece (f1ToDrop n Q2) s)
      (fun z hz => hQ (n - s) z hz) q hq
    exact congrArg₂ (fun x y => ((f1MultiFact _ : ℂ))⁻¹ * x * y) h1 h2
  · rfl

private lemma h4c2cUnitSquare_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZProd, h4c2cUnitSquare_f1ToDrop_ofDrop]
  exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    hP.2 hQ.2 (h4c2cUnitSquare_f1ZOne_analytic hP.2.1 hP.2.2.1).2).2.2.2

private lemma h4c2cUnitSquare_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have h1 := h4c2cUnitSquare_f1ZOne_analytic hP.2.1 hP.2.2.1
  have hL := (hF1.1 U m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
    hP.2 h1.2 h1.2).1
  intro d q hq
  simp only [f1ZProd, zero_add, f1OfDrop]
  split_ifs with hd
  · have hEq : f1ToDrop 0 f1ZOne = f1DropOne := h4c2cUnitSquare_f1ToDrop_ofDrop 0 f1DropOne
    rw [hEq, hL (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2cUnitSquare_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have hA := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
    hP.2 hQ.2 hR.2).2.2.1
  intro d q hq
  simp only [f1ZProd, h4c2cUnitSquare_f1ToDrop_ofDrop, f1OfDrop, add_assoc]
  split_ifs with hd
  · exact hA (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4c2cUnitSquare_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZAdjoint, h4c2cUnitSquare_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4c2cUnitSquare_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have hR := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZProd, h4c2cUnitSquare_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact hR (m + n - d).toNat q hq
  · rfl

private lemma h4c2cUnitSquare_f1ZProd_firstUnit {U : Set F1PhasePt} {P Q : F1ZSym}
    (hU1 : f1FirstUnitClass U P) (hU2 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop,
    hU1.2 q hq, hU2.2 q hq]

private lemma h4c2cUnitSquare_f1ZProd_unitary
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (hWo : IsOpen W)
    {A B : F1ZSym} (hAa : f1ZIsAnalytic 0 W A) (hBa : f1ZIsAnalytic 0 W B)
    (hAul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne)
    (hAur : f1ZEqOn W (f1ZProd 0 0 A (f1ZAdjoint 0 A)) f1ZOne)
    (hBul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne)
    (hBur : f1ZEqOn W (f1ZProd 0 0 B (f1ZAdjoint 0 B)) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne ∧
    f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) f1ZOne := by
  have hAaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hAa
  have hBaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hBa
  have hAB := h4c2cUnitSquare_f1ZProd_analytic hF1 hAa hBa
  have hBaAa := h4c2cUnitSquare_f1ZProd_analytic hF1 hBaa hAaa
  constructor
  · refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0
      (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hAa hBa) (h4c2cUnitSquare_f1ZEqOn_refl _ _)) ?_
    refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_assoc hF1 hBaa hAaa hAB) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) B :=
      h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZProd_assoc hF1 hAaa hAa hBa))
        (h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 hAul (h4c2cUnitSquare_f1ZEqOn_refl _ _))
          (h4c2cUnitSquare_f1ZProd_one_left hF1 hBa))
    exact h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 (h4c2cUnitSquare_f1ZEqOn_refl _ _) hmid) hBul
  · refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 (h4c2cUnitSquare_f1ZEqOn_refl _ _)
      (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hAa hBa)) ?_
    refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_assoc hF1 hAa hBa hBaAa) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) (f1ZAdjoint 0 A) :=
      h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZProd_assoc hF1 hBa hBaa hAaa))
        (h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 hBur (h4c2cUnitSquare_f1ZEqOn_refl _ _))
          (h4c2cUnitSquare_f1ZProd_one_left hF1 hAaa))
    exact h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 (h4c2cUnitSquare_f1ZEqOn_refl _ _) hmid) hAur

private lemma h4c2cUnitSquare_f1ZAd_comp
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Vt : Set F1PhasePt} (hVto : IsOpen Vt) {m : ℤ}
    {X Y B : F1ZSym}
    (hXa : f1ZIsAnalytic 0 Vt X) (hYa : f1ZIsAnalytic 0 Vt Y) (hBa : f1ZIsAnalytic m Vt B) :
    f1ZEqOn Vt (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd m 0 (f1ZProd 0 m Y B) (f1ZAdjoint 0 Y))) (f1ZAdjoint 0 X)) := by
  have hXaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hXa
  have hYaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hYa
  have hYB := h4c2cUnitSquare_f1ZProd_analytic hF1 hYa hBa
  have h0m : (0 : ℤ) + m = m := zero_add m
  have hm0 : m + (0 : ℤ) = m := add_zero m
  have h1 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X))) := by
    have hass := h4c2cUnitSquare_f1ZProd_assoc hF1 hXa hYa hBa
    rw [zero_add, zero_add] at hass
    exact h4c2cUnitSquare_f1ZProd_congr hVto m 0 hass (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hXa hYa)
  have hXYB' : f1ZIsAnalytic m Vt (f1ZProd 0 m X (f1ZProd 0 m Y B)) := by
    have h := h4c2cUnitSquare_f1ZProd_analytic hF1 hXa (by rwa [zero_add] at hYB)
    rwa [zero_add] at h
  have h2 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X)))
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZAdjoint 0 Y)) (f1ZAdjoint 0 X)) := by
    have h := h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZProd_assoc hF1 hXYB' hYaa hXaa)
    rwa [add_zero, add_zero] at h
  have h3 := h4c2cUnitSquare_f1ZProd_assoc hF1 hXa (by rwa [zero_add] at hYB) hYaa
  rw [h0m, hm0] at h3
  have h4 := h4c2cUnitSquare_f1ZProd_congr hVto m 0 h3 (h4c2cUnitSquare_f1ZEqOn_refl Vt (f1ZAdjoint 0 X))
  exact h4c2cUnitSquare_f1ZEqOn_trans h1 (h4c2cUnitSquare_f1ZEqOn_trans h2 h4)

private theorem roundtrip_family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private lemma ad_input_eq {W : Set F1PhasePt} (ho : IsOpen W) (m : ℤ)
    (G : F1ZSym) {A B : F1ZSym} (h : f1ZEqOn W A B) :
    f1ZEqOn W (g5Ad G m A) (g5Ad G m B) :=
  h4c2cUnitSquare_f1ZProd_congr ho m 0
    (h4c2cUnitSquare_f1ZProd_congr ho 0 m (fun _ _ _ => rfl) h) (fun _ _ _ => rfl)

private lemma normalized_product (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (ho : IsOpen W) {P Q : F1ZSym}
    (hP : g5IsNormalizedUnitary W P) (hQ : g5IsNormalizedUnitary W Q) :
    g5IsNormalizedUnitary W (f1ZProd 0 0 P Q) :=
  ⟨h4c2cUnitSquare_f1ZProd_analytic hF1 hP.1 hQ.1,
    h4c2cUnitSquare_f1ZProd_firstUnit hP.2.1 hQ.2.1,
    h4c2cUnitSquare_f1ZProd_unitary hF1 ho hP.1 hQ.1
      hP.2.2.1 hP.2.2.2 hQ.2.2.1 hQ.2.2.2⟩

private lemma normalized_image (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} (ho : IsOpen V) {K : F1ZSym → F1ZSym}
    {Φ : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hmap : MapsTo Φ V U) (hK : f1IsLocalOpMap U V K (fun f q => f (Φ q)))
    (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V (K P) := by
  obtain ⟨hCong, hOne, _, _, hAn, hProd, hStar⟩ := hK
  have hKa := hAn 0 P hP.1
  have hPa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hP.1
  have hStarP := h4c2cUnitSquare_f1ZEqOn_symm (hStar 0 P hP.1)
  refine ⟨hKa.1, ⟨hKa.1.1, fun q hq => (hKa.2 q hq).trans (hP.2.1.2 _ (hmap hq))⟩, ?_, ?_⟩
  · exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr ho 0 0 hStarP (fun _ _ _ => rfl))
      (h4c2cUnitSquare_f1ZEqOn_trans
        (h4c2cUnitSquare_f1ZEqOn_symm (hProd 0 0 (f1ZAdjoint 0 P) P hPa hP.1))
        (h4c2cUnitSquare_f1ZEqOn_trans (hCong _ _ hP.2.2.1) hOne))
  · exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr ho 0 0 (fun _ _ _ => rfl) hStarP)
      (h4c2cUnitSquare_f1ZEqOn_trans
        (h4c2cUnitSquare_f1ZEqOn_symm (hProd 0 0 P (f1ZAdjoint 0 P) hP.1 hPa))
        (h4c2cUnitSquare_f1ZEqOn_trans (hCong _ _ hP.2.2.2) hOne))

private lemma image_ad (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} (ho : IsOpen V)
    {K : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hK : f1IsLocalOpMap U V K (fun f q => f (Φ q)))
    {m : ℤ} {G X : F1ZSym} (hG : f1ZIsAnalytic 0 U G) (hX : f1ZIsAnalytic m U X) :
    f1ZEqOn V (K (g5Ad G m X)) (g5Ad (K G) m (K X)) := by
  obtain ⟨_, _, _, _, _, hProd, hStar⟩ := hK
  have hGX : f1ZIsAnalytic m U (f1ZProd 0 m G X) := by
    simpa only [zero_add] using h4c2cUnitSquare_f1ZProd_analytic hF1 hG hX
  exact h4c2cUnitSquare_f1ZEqOn_trans
    (hProd m 0 _ _ hGX (h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hG))
    (h4c2cUnitSquare_f1ZProd_congr ho m 0 (hProd 0 m _ _ hG hX) (hStar 0 G hG))

private theorem same_unit_of_coordinate_implementers
    (hQuant : T_h_4a_sheaf_contact_quant_v1) (hContracts : T_h_4a_closed_star_and_contracts_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (hSector : U ⊆ f1ConicSector)
    {P Q : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hPi : f1FirstUnitClass U P)
    (hPl : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne)
    (hPr : f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne)
    (hQ : f1ZIsAnalytic 0 U Q) (hQi : f1FirstUnitClass U Q)
    (hQl : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 Q) Q) f1ZOne)
    (hCoord : ∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i))
    (hEq : ∀ i : Fin 3, f1ZEqOn U
      (f1ZProd 0 0 (f1ZProd 0 0 P (f1ZCoordY i)) (f1ZAdjoint 0 P))
      (f1ZProd 0 0 (f1ZProd 0 0 Q (f1ZCoordY i)) (f1ZAdjoint 0 Q))) :
    f1ZEqOn U Q P := by
  have hAlg := hB2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,hMono,_⟩ := hAlg
  have hId : f1IsSheafLocalOpMap U U id id := by
    intro A B _ _ _ hBo hBc _ hMap
    exact ⟨fun p q h d w hw => h d w (hMap hw),fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun m r hr => by
        change f1ZIsAnalytic m B r ∧ ∀ q ∈ B, f1Principal m r q = f1Principal m r q
        exact ⟨hMono m A B r hBo hBc hMap hr,fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨hAd,hVal⟩ := hContracts.2.2.1 U P hU hUc hSector hP hPi hPl hPr
  let hId' : ℂ → F1ZSym → F1ZSym := fun _ R => R
  let Ad := fun (_ : ℂ) => h4AdUnit U P
  have hFamily (i : Fin 3) : h2FamilyIsAnalytic 0 (Set.univ : Set ℂ) U
      (fun t => Ad t (hId' t (f1ZCoordY i))) :=
    roundtrip_family_const isOpen_univ
      ((hAd U U hU hUc Subset.rfl hU hUc Subset.rfl (Set.mapsTo_id U)).2.2.2.2.1 _ _ (hCoord i)).1
  obtain ⟨R,_,_,hR⟩ :=
    hQuant.2 ℂ Set.univ U U (fun _ => id) (fun _ => id) hId' hId' Ad
      isOpen_univ hU hUc hSector hU hUc hSector
      (fun _ _ => ⟨continuousOn_id,continuousOn_id,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
        Set.mapsTo_id U,Set.mapsTo_id U,fun _ _ => rfl,fun _ _ => rfl⟩)
      (fun _ _ => hId) (fun _ _ => hId) (fun _ _ => hAd)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hFamily
  have hRP := (hR (0 : ℂ) (Set.mem_univ _)).2.2.2.2 P hP hPi hPl
    (fun i => (hVal U 0 (f1ZCoordY i) hU hUc Subset.rfl (hCoord i)).1)
  have hRQ := (hR (0 : ℂ) (Set.mem_univ _)).2.2.2.2 Q hQ hQi hQl
    (fun i d q hq => ((hVal U 0 (f1ZCoordY i) hU hUc Subset.rfl (hCoord i)).1 d q hq).trans (hEq i d q hq))
  exact fun d q hq => (hRQ d q hq).trans (hRP d q hq).symm

theorem S_h_4c2c_fixed_roundtrip_normalized_double_law_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hQuant : T_h_4a_sheaf_contact_quant_v1)
    (hContracts : T_h_4a_closed_star_and_contracts_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2c_fixed_roundtrip_normalized_double_law_v1 := by
  intro V W U δ φ K₁ K₂ L₁ L₂ τ T₁ T₂ P₁ P₂ hW hWc hSect hMap hΦ hT1 hT2 hP1 hP2
    hK2 hFirst hSecond hCompare₁ hCompare₂ hCoord hPre
  let A := f1ZProd 0 0 P₁ T₁
  let B := f1ZProd 0 0 T₂ (φ P₂)
  have hPφ := normalized_image hF1 hW hMap hΦ hP2
  have hA : g5IsNormalizedUnitary W A := normalized_product hF1 hW hP1 hT1
  have hB : g5IsNormalizedUnitary W B := normalized_product hF1 hW hT2 hPφ
  have hEq : ∀ i : Fin 3, f1ZEqOn W (g5Ad A 0 (f1ZCoordY i)) (g5Ad B 0 (f1ZCoordY i)) := by
    intro i
    obtain ⟨X,hX,hImage⟩ := hPre i
    have hAn := hK2 X hX
    have hΦAn := (hΦ.2.2.2.2.1 0 (K₂ X) hAn).1
    have hLeft := h4c2cUnitSquare_f1ZEqOn_trans (hCompare₁ X hX)
      (h4c2cUnitSquare_f1ZEqOn_trans (ad_input_eq hW 0 P₁ (hFirst X hX))
        (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZAd_comp hF1 hW hP1.1 hT1.1 hΦAn)))
    have hInner := h4c2cUnitSquare_f1ZEqOn_trans (hΦ.1 _ _ (hCompare₂ X hX))
      (image_ad hF1 hW hΦ hP2.1 hAn)
    have hRight := h4c2cUnitSquare_f1ZEqOn_trans (hSecond X hX)
      (h4c2cUnitSquare_f1ZEqOn_trans (ad_input_eq hW 0 T₂ hInner)
        (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZAd_comp hF1 hW hT2.1 hPφ.1 hΦAn)))
    exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZEqOn_symm (ad_input_eq hW 0 A hImage))
      (h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm hLeft)
        (h4c2cUnitSquare_f1ZEqOn_trans hRight (ad_input_eq hW 0 B hImage)))
  exact same_unit_of_coordinate_implementers hQuant hContracts hB2 hW hWc hSect
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hB.1 hB.2.1 hB.2.2.1 hCoord hEq

end ProjectiveTwistorEinsteinGerms.Cards

end
