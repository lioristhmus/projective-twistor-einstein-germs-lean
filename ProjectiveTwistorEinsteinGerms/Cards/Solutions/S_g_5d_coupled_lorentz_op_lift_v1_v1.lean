module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5d_coupled_lorentz_op_lift_v1
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Proof of Theorem G.5d: Coupled Lorentz Antilinear Lift, Compatible Root Calibration,
and Real Module Square (`S_g_5d_coupled_lorentz_op_lift_v1_v1`)

Proves `T_g_5d_coupled_lorentz_op_lift_v1` cleanly from:
- `T_f_1_local_model_and_finite_descent_v1` (algebraic product/adjoint associativity & closure),
- `T_f_8_relative_normalized_inner_v1` (Lemma F.8 Clause 7 Gevrey-1 relative inner unit & Clause 5a
  uniqueness for `Z_U`, `Z_cU`, and `J_U(Z̄_U) = Z_{cU}`),
- `T_g_1_local_model_v1` (local module action laws & division for Real module square and witness),
- `T_g_3_moving_modules_and_framing_v1` (Clause 3d analytic-guarded Schur for framed Real module square),
- `T_5_7_calibrated_affine_equivalence_v1` (Clause 3 calibrated-affine Lorentzian reality equivalence),
- `T_8_4_real_spin_arrows_v1` (Proposition 8.4 real Lorentz physical arrows and spin-arrow equivalence).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### Part 0: Complex Conjugation Geometry, Analyticity, and Derivative Calculus -/

private theorem g5d_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext i; simp [conjVec]

private theorem g5d_conjPhasePt_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q := by
  apply Prod.ext <;> exact g5d_conjVec_invol _

private theorem g5d_conjPhasePt_add (q1 q2 : F1PhasePt) :
    g5ConjPhasePt (q1 + q2) = g5ConjPhasePt q1 + g5ConjPhasePt q2 := by
  apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])

private theorem g5d_conjPhasePt_smul (c : ℂ) (q : F1PhasePt) :
    g5ConjPhasePt (c • q) = (star c) • g5ConjPhasePt q := by
  apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])

private theorem g5d_conjPhasePt_norm (q : F1PhasePt) : ‖g5ConjPhasePt q‖ = ‖q‖ := by
  have hvec : ∀ v : F1Coord, ‖conjVec v‖ = ‖v‖ := fun v => by
    simp only [Pi.norm_def, conjVec, nnnorm_star]
  simp only [Prod.norm_def, g5ConjPhasePt, hvec]

private theorem g5d_conjPhasePt_continuous : Continuous g5ConjPhasePt := by
  refine Continuous.prodMk ?_ ?_
  · rw [continuous_pi_iff]; intro i
    exact Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)
  · rw [continuous_pi_iff]; intro i
    exact Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd)

private theorem g5d_conjPhaseSet_open {U : Set F1PhasePt} (hOU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) :=
  hOU.preimage g5d_conjPhasePt_continuous

private theorem g5d_conjPhaseSet_conic {U : Set F1PhasePt} (hCU : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := by
  intro q hq c hc
  change (conjVec q.1, conjVec (c • q.2)) ∈ U
  have h1 : conjVec (c • q.2) = (star c) • conjVec q.2 := by funext i; simp [conjVec]
  rw [h1]
  exact hCU (g5ConjPhasePt q) hq (star c) (star_ne_zero.mpr hc)

private theorem g5d_conj_analyticAt {f : F1PhasePt → ℂ} {q0 : F1PhasePt}
    (hf : AnalyticAt ℂ f (g5ConjPhasePt q0)) :
    AnalyticAt ℂ (fun q => star (f (g5ConjPhasePt q))) q0 := by
  obtain ⟨p, r, hp⟩ := hf
  let pConj : FormalMultilinearSeries ℂ F1PhasePt ℂ := fun n =>
    MultilinearMap.mkContinuous
      { toFun := fun v => star (p n (fun i => g5ConjPhasePt (v i)))
        map_update_add' := fun v i x y => by
          classical
          have hupd : (fun j => g5ConjPhasePt (Function.update v i (x + y) j)) =
              Function.update (fun j => g5ConjPhasePt (v j)) i (g5ConjPhasePt x + g5ConjPhasePt y) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [g5d_conjPhasePt_add]
            · simp [hj]
          have hupd1 : (fun j => g5ConjPhasePt (Function.update v i x j)) =
              Function.update (fun j => g5ConjPhasePt (v j)) i (g5ConjPhasePt x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          have hupd2 : (fun j => g5ConjPhasePt (Function.update v i y j)) =
              Function.update (fun j => g5ConjPhasePt (v j)) i (g5ConjPhasePt y) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hupd1, hupd2, (p n).map_update_add, star_add]
        map_update_smul' := fun v i c x => by
          classical
          have hupd : (fun j => g5ConjPhasePt (Function.update v i (c • x) j)) =
              Function.update (fun j => g5ConjPhasePt (v j)) i ((star c) • g5ConjPhasePt x) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [g5d_conjPhasePt_smul]
            · simp [hj]
          have hupd1 : (fun j => g5ConjPhasePt (Function.update v i x j)) =
              Function.update (fun j => g5ConjPhasePt (v j)) i (g5ConjPhasePt x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hupd1, (p n).map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
      ‖p n‖
      (fun v => by
        change ‖star (p n (fun i => g5ConjPhasePt (v i)))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
        rw [norm_star]
        calc ‖p n (fun i => g5ConjPhasePt (v i))‖
            ≤ ‖p n‖ * ∏ i, ‖g5ConjPhasePt (v i)‖ := (p n).le_opNorm _
          _ = ‖p n‖ * ∏ i, ‖v i‖ := by simp_rw [g5d_conjPhasePt_norm])
  have hnorm_le : ∀ n, ‖pConj n‖ ≤ ‖p n‖ := fun n =>
    MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hrad : p.radius ≤ pConj.radius := by
    rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]
    refine iSup_le fun r' => iSup_le fun C => iSup_le fun hC => ?_
    refine le_iSup_of_le r' (le_iSup_of_le C (le_iSup_of_le ?_ le_rfl))
    intro n
    exact (mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r'.coe_nonneg n)).trans (hC n)
  refine ⟨pConj, r, hp.r_le.trans hrad, hp.r_pos, fun {y} hy => ?_⟩
  have hy' : g5ConjPhasePt y ∈ Metric.eball (0 : F1PhasePt) r := by
    rw [Metric.mem_eball, edist_zero_right] at hy ⊢
    have hnn : ‖g5ConjPhasePt y‖₊ = ‖y‖₊ := NNReal.coe_inj.mp (g5d_conjPhasePt_norm y)
    simpa [enorm_eq_nnnorm, hnn] using hy
  have hsum := HasSum.map (hp.hasSum hy') (starAddEquiv : ℂ ≃+ ℂ) continuous_star
  have hEq : ((starAddEquiv : ℂ ≃+ ℂ) ∘ fun n => p n (fun _ => g5ConjPhasePt y)) =
      fun n => pConj n (fun _ => y) := funext fun _ => rfl
  rw [hEq, ← g5d_conjPhasePt_add] at hsum
  exact hsum

private theorem g5d_conj_fderiv {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f (g5ConjPhasePt q)) (v : F1PhasePt) (hv : g5ConjPhasePt v = v) :
    fderiv ℂ (fun z => star (f (g5ConjPhasePt z))) q v = star (fderiv ℂ f (g5ConjPhasePt q) v) := by
  let L := fderiv ℂ f (g5ConjPhasePt q)
  have hL : HasFDerivAt f L (g5ConjPhasePt q) := hf.hasFDerivAt
  let Lc : F1PhasePt →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun w => star (L (g5ConjPhasePt w))
        map_add' := fun w1 w2 => by rw [g5d_conjPhasePt_add, map_add, star_add]
        map_smul' := fun c w => by
          rw [g5d_conjPhasePt_smul, map_smul, smul_eq_mul, star_mul', star_star]
          simp }
      ‖L‖
      (fun w => by
        change ‖star (L (g5ConjPhasePt w))‖ ≤ ‖L‖ * ‖w‖
        rw [norm_star, ← g5d_conjPhasePt_norm w]
        exact L.le_opNorm _)
  have hLc : HasFDerivAt (fun z => star (f (g5ConjPhasePt z))) Lc q := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
    rw [Asymptotics.isLittleO_iff] at hL ⊢
    intro c hc
    have hev := hL hc
    have hcont0 : Tendsto g5ConjPhasePt (𝓝 0) (𝓝 0) := by
      have h0 : g5ConjPhasePt 0 = 0 := by apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
      have hc : Tendsto g5ConjPhasePt (𝓝 (0 : F1PhasePt)) (𝓝 (g5ConjPhasePt 0)) :=
        g5d_conjPhasePt_continuous.continuousAt
      rwa [h0] at hc
    filter_upwards [hcont0.eventually hev] with h hh
    have hEq : star (f (g5ConjPhasePt (q + h))) - star (f (g5ConjPhasePt q)) - Lc h =
        star (f (g5ConjPhasePt q + g5ConjPhasePt h) - f (g5ConjPhasePt q) - L (g5ConjPhasePt h)) := by
      rw [g5d_conjPhasePt_add]; simp [Lc]
    rw [hEq, norm_star, ← g5d_conjPhasePt_norm h]
    exact hh
  rw [hLc.fderiv]
  change star (L (g5ConjPhasePt v)) = star (L v)
  rw [hv]

private theorem g5d_conj_dirD_iter {U : Set F1PhasePt} (hOU : IsOpen U)
    {v : F1PhasePt} (hv : g5ConjPhasePt v = v) (k : ℕ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ f1ConjPhaseSet U,
      ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (f (g5ConjPhasePt z)))) q =
        star (((fun h z => fderiv ℂ h z v)^[k] f) (g5ConjPhasePt q)) := by
  have hDirAna : ∀ {V : Set F1PhasePt} {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g V → AnalyticOnNhd ℂ (fun z => fderiv ℂ g z v) V := fun hg z hz =>
    (ContinuousLinearMap.apply ℂ ℂ v).analyticAt _ |>.comp (hg z hz).fderiv
  have hDirIterAna : ∀ (m : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[m] g) U := by
    intro m; induction m with
    | zero => intro _ hg; exact hg
    | succ m ih => intro g hg; rw [Function.iterate_succ']; exact hDirAna (ih hg)
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hOconj : IsOpen (f1ConjPhaseSet U) := g5d_conjPhaseSet_open hOU
    have hev : (fun h z => fderiv ℂ h z v)^[k] (fun z => star (f (g5ConjPhasePt z))) =ᶠ[𝓝 q]
        fun z => star (((fun h w => fderiv ℂ h w v)^[k] f) (g5ConjPhasePt z)) :=
      Filter.eventually_of_mem (hOconj.mem_nhds hq) ih
    rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq]
    exact g5d_conj_fderiv ((hDirIterAna k hf _ hq).differentiableAt) v hv

private theorem g5d_conj_f1IterP {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ f1ConjPhaseSet U,
      f1IterP α (fun z => star (f (g5ConjPhasePt z))) q = star (f1IterP α f (g5ConjPhasePt q)) := by
  have hDirAna : ∀ (v : F1PhasePt) (m : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[m] g) U := by
    intro v m; induction m with
    | zero => intro _ hg; exact hg
    | succ m ih =>
      intro g hg; rw [Function.iterate_succ']
      exact fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih hg z hz).fderiv
  have hDirCongr : ∀ (v : F1PhasePt) (m : ℕ) {g1 g2 : F1PhasePt → ℂ},
      Set.EqOn g1 g2 (f1ConjPhaseSet U) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[m] g1) ((fun h z => fderiv ℂ h z v)^[m] g2) (f1ConjPhaseSet U) := by
    intro v m; induction m with
    | zero => intro _ _ h; exact h
    | succ m ih =>
      intro g1 g2 h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem ((g5d_conjPhaseSet_open hOU).mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hv_real : ∀ i : Fin 3, g5ConjPhasePt ((0 : F1Coord), Pi.single i (1 : ℂ)) = (0, Pi.single i 1) := by
    intro i; apply Prod.ext
    · funext j; simp [g5ConjPhasePt, conjVec]
    · funext j; by_cases hj : j = i <;> simp [g5ConjPhasePt, conjVec, hj]
  have h0 := g5d_conj_dirD_iter hOU (hv_real 0) (α 0) hf
  have h0a := hDirAna (0, Pi.single 0 1) (α 0) hf
  have h1 := g5d_conj_dirD_iter hOU (hv_real 1) (α 1) h0a
  have h1a := hDirAna (0, Pi.single 1 1) (α 1) h0a
  have h2 := g5d_conj_dirD_iter hOU (hv_real 2) (α 2) h1a
  intro q hq
  unfold f1IterP
  exact (hDirCongr (0, Pi.single 2 1) (α 2)
    (fun z hz => (hDirCongr (0, Pi.single 1 1) (α 1) h0 hz).trans (h1 z hz)) hq).trans (h2 q hq)

private theorem g5d_conj_f1IterY {U : Set F1PhasePt} (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ f1ConjPhaseSet U,
      f1IterY α (fun z => star (f (g5ConjPhasePt z))) q = star (f1IterY α f (g5ConjPhasePt q)) := by
  have hDirAna : ∀ (v : F1PhasePt) (m : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[m] g) U := by
    intro v m; induction m with
    | zero => intro _ hg; exact hg
    | succ m ih =>
      intro g hg; rw [Function.iterate_succ']
      exact fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih hg z hz).fderiv
  have hDirCongr : ∀ (v : F1PhasePt) (m : ℕ) {g1 g2 : F1PhasePt → ℂ},
      Set.EqOn g1 g2 (f1ConjPhaseSet U) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[m] g1) ((fun h z => fderiv ℂ h z v)^[m] g2) (f1ConjPhaseSet U) := by
    intro v m; induction m with
    | zero => intro _ _ h; exact h
    | succ m ih =>
      intro g1 g2 h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem ((g5d_conjPhaseSet_open hOU).mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hv_real : ∀ i : Fin 3, g5ConjPhasePt (Pi.single i (1 : ℂ), (0 : F1Coord)) = (Pi.single i 1, 0) := by
    intro i; apply Prod.ext
    · funext j; by_cases hj : j = i <;> simp [g5ConjPhasePt, conjVec, hj]
    · funext j; simp [g5ConjPhasePt, conjVec]
  have h0 := g5d_conj_dirD_iter hOU (hv_real 0) (α 0) hf
  have h0a := hDirAna (Pi.single 0 1, 0) (α 0) hf
  have h1 := g5d_conj_dirD_iter hOU (hv_real 1) (α 1) h0a
  have h1a := hDirAna (Pi.single 1 1, 0) (α 1) h0a
  have h2 := g5d_conj_dirD_iter hOU (hv_real 2) (α 2) h1a
  intro q hq
  unfold f1IterY
  exact (hDirCongr (Pi.single 2 1, 0) (α 2)
    (fun z hz => (hDirCongr (Pi.single 1 1, 0) (α 1) h0 hz).trans (h1 z hz)) hq).trans (h2 q hq)

/-! ### Part 1: Symbol Algebra Helpers and `f1ZConj` Functor Properties -/

private theorem g5d_f1ZIsAnalytic_conj {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P) := by
  refine ⟨fun d hd q hq => by
      change star (P d (conjVec q.1) (conjVec q.2)) = 0
      rw [hP.1 d hd (conjVec q.1, conjVec q.2) hq, star_zero],
    g5d_conjPhaseSet_open hP.2.1, g5d_conjPhaseSet_conic hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨fun q hq => g5d_conj_analyticAt ((hP.2.2.2.1 r).1 (g5ConjPhasePt q) hq), fun q hq c hc => ?_⟩
    change star (P (m - r) (conjVec q.1) (conjVec (c • q.2))) =
      c ^ (m - (r : ℤ)) * star (P (m - r) (conjVec q.1) (conjVec q.2))
    have hsm : conjVec (c • q.2) = (star c) • conjVec q.2 := by funext i; simp [conjVec]
    rw [hsm]
    have hhom := (hP.2.2.2.1 r).2 (g5ConjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
    change P (m - r) (conjVec q.1) ((star c) • conjVec q.2) =
      (star c) ^ (m - (r : ℤ)) * P (m - r) (conjVec q.1) (conjVec q.2) at hhom
    rw [hhom, star_mul', star_zpow₀, star_star]
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 (g5ConjPhasePt '' K)
      (hK.image g5d_conjPhasePt_continuous) (Set.image_subset_iff.mpr fun q hq => hKU hq)
    refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
    change ‖star (P (m - r) (conjVec q.1) (conjVec q.2))‖ ≤ _
    rw [norm_star]
    exact hG r (g5ConjPhasePt q) ⟨q, hq, rfl⟩

private theorem g5d_f1ZConj_prod {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q))
      (f1ZProd m n (f1ZConj P) (f1ZConj Q)) := by
  intro d q hq
  change star (f1ZProd m n P Q d (conjVec q.1) (conjVec q.2)) =
    f1ZProd m n (f1ZConj P) (f1ZConj Q) d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · unfold f1DropProd f1MultiSum
    simp only [star_sum, star_mul', star_inv₀, star_natCast]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 := g5d_conj_f1IterP hP.2.1 ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (hP.2.2.2.1 r).1 q hq
    have h2 := g5d_conj_f1IterY hQ.2.1 ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (hQ.2.2.2.1 s).1 q hq
    have h1' : f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
        (f1Piece (f1ToDrop m (f1ZConj P)) r) (q.1, q.2) =
      star (f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
        (f1Piece (f1ToDrop m P) r) (conjVec q.1, conjVec q.2)) := h1
    have h2' : f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
        (f1Piece (f1ToDrop n (f1ZConj Q)) s) (q.1, q.2) =
      star (f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
        (f1Piece (f1ToDrop n Q) s) (conjVec q.1, conjVec q.2)) := h2
    rw [h1', h2']
  · simp

private theorem g5d_f1ZConj_adjoint {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P)) (f1ZAdjoint m (f1ZConj P)) := by
  have hDirAna : ∀ (v : F1PhasePt) (k : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] g) U := by
    intro v k; induction k with
    | zero => intro _ hg; exact hg
    | succ k ih =>
      intro g hg; rw [Function.iterate_succ']
      exact fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih hg z hz).fderiv
  intro d q hq
  change star (f1ZAdjoint m P d (conjVec q.1) (conjVec q.2)) =
    f1ZAdjoint m (f1ZConj P) d q.1 q.2
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · unfold f1DropAdjoint f1MultiSum
    simp only [star_sum, star_mul', star_inv₀, star_natCast]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg_ana : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U := fun z hz => by
      have hz' : (z.1, -z.2) ∈ U := by simpa [neg_one_smul] using hP.2.2.1 z hz (-1) (by norm_num)
      exact ((hP.2.2.2.1 r).1 (z.1, -z.2) hz').comp
        (f := fun w : F1PhasePt => (w.1, -w.2)) (analyticAt_fst.prod analyticAt_snd.neg)
    have hY_ana : AnalyticOnNhd ℂ
        (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop m P) r))) U :=
      hDirAna _ _ (hDirAna _ _ (hDirAna _ _ hneg_ana))
    have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {g1 g2 : F1PhasePt → ℂ},
        Set.EqOn g1 g2 (f1ConjPhaseSet U) →
        Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g1) ((fun h z => fderiv ℂ h z v)^[k] g2) (f1ConjPhaseSet U) := by
      intro v k; induction k with
      | zero => intro _ _ h; exact h
      | succ k ih =>
        intro g1 g2 h z hz
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev := Filter.eventually_of_mem ((g5d_conjPhaseSet_open hP.2.1).mem_nhds hz) (ih h)
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
    have hneg_comm : f1NegMom (f1Piece (f1ToDrop m (f1ZConj P)) r) =
        fun z => star (f1NegMom (f1Piece (f1ToDrop m P) r) (g5ConjPhasePt z)) := by
      funext z
      have hnegv : conjVec (-z.2) = -conjVec z.2 := by funext i; simp [conjVec]
      simp [f1NegMom, f1Piece, f1ToDrop, f1ZConj, g5ConjPhasePt, hnegv]
    have hY_eq : Set.EqOn
        (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop m (f1ZConj P)) r)))
        (fun z => star (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1]
          (f1NegMom (f1Piece (f1ToDrop m P) r)) (g5ConjPhasePt z))) (f1ConjPhaseSet U) := by
      intro z hz; rw [hneg_comm]; exact g5d_conj_f1IterY hP.2.1 _ hneg_ana z hz
    have hP_eq : f1IterP ![a0, a1, (m - d).toNat - r - a0 - a1]
          (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop m (f1ZConj P)) r))) (q.1, q.2) =
        star (f1IterP ![a0, a1, (m - d).toNat - r - a0 - a1]
          (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop m P) r)))
          (conjVec q.1, conjVec q.2)) := by
      have h1 := hDirCongr (0, Pi.single 2 1) ((m - d).toNat - r - a0 - a1)
        (hDirCongr (0, Pi.single 1 1) a1 (hDirCongr (0, Pi.single 0 1) a0 hY_eq)) hq
      have h2 := g5d_conj_f1IterP hP.2.1 ![a0, a1, (m - d).toNat - r - a0 - a1] hY_ana q hq
      exact h1.trans h2
    rw [hP_eq]
  · simp

private theorem g5d_f1ZProd_congr {U : Set F1PhasePt} (hOU : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g U → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f)
        ((fun h z => fderiv ℂ h z v)^[k] g) U := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro f g h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hOU.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  intro d q hq
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · unfold f1DropProd
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 : f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop m P1) r) q =
        f1IterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop m P2) r) q :=
      hDirCongr (0, Pi.single 2 1) ((m + n - d).toNat - r - s - a0 - a1)
        (hDirCongr (0, Pi.single 1 1) a1 (hDirCongr (0, Pi.single 0 1) a0
          (fun z hz => hP (m - r) z hz))) hq
    have h2 : f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop n Q1) s) q =
        f1IterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] (f1Piece (f1ToDrop n Q2) s) q :=
      hDirCongr (Pi.single 2 1, 0) ((m + n - d).toNat - r - s - a0 - a1)
        (hDirCongr (Pi.single 1 1, 0) a1 (hDirCongr (Pi.single 0 1, 0) a0
          (fun z hz => hQ (n - s) z hz))) hq
    exact congrArg₂ (· * ·) (congrArg _ h1) h2
  · rfl

private theorem g5d_f1ZAdjoint_congr {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (m : ℤ)
    {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g U → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f)
        ((fun h z => fderiv ℂ h z v)^[k] g) U := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro f g h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hOU.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · unfold f1DropAdjoint
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P1) r)) (f1NegMom (f1Piece (f1ToDrop m P2) r)) U :=
      fun z hz => hP (m - r) (z.1, -z.2) (by simpa [neg_one_smul] using hCU z hz (-1) (by norm_num))
    have hY := hDirCongr (Pi.single 2 1, 0) ((m - d).toNat - r - a0 - a1)
      (hDirCongr (Pi.single 1 1, 0) a1 (hDirCongr (Pi.single 0 1, 0) a0 hneg))
    have h1 : f1IterP ![a0, a1, (m - d).toNat - r - a0 - a1]
          (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop m P1) r))) q =
        f1IterP ![a0, a1, (m - d).toNat - r - a0 - a1]
          (f1IterY ![a0, a1, (m - d).toNat - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop m P2) r))) q :=
      hDirCongr (0, Pi.single 2 1) ((m - d).toNat - r - a0 - a1)
        (hDirCongr (0, Pi.single 1 1) a1 (hDirCongr (0, Pi.single 0 1) a0 hY)) hq
    exact congrArg _ h1
  · rfl

private theorem g5d_f1ZIsAnalytic_of_eqOn {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq),
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
        (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => hEq (m - r) z hz),
      fun q hq c hc => ?_⟩
    change Q (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * Q (m - r) q.1 q.2
    rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]
    exact (hP.2.2.2.1 r).2 q hq c hc
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun r q hq => by
      change ‖Q (m - r) q.1 q.2‖ ≤ _; rw [← hEq (m - r) q (hKU hq)]; exact hG r q hq⟩

private theorem g5d_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), hOV, hCV,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem g5d_f1ZIsAnalytic_zero (m : ℤ) {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
    fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
    fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private theorem g5d_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ 0 := (by omega); simp [f1ZOne, f1OfDrop, hnd],
    hOU, hCU, fun r => ?_, fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [heq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop 0 f1ZOne) (r + 1) = fun _ => (0 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [heq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · cases r with
    | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    | succ r =>
      have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
      change ‖f1ZOne ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _
      simp only [f1ZOne, f1OfDrop, hle, ↓reduceIte, htn, f1DropOne, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, norm_zero]
      positivity

private theorem g5d_f1ZIsAnalytic_coordY (a : Fin 3) {U : Set F1PhasePt}
    (hOU : IsOpen U) (hCU : f1IsConic U) : f1ZIsAnalytic 0 U (f1ZCoordY a) := by
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ 0 := (by omega); simp [f1ZCoordY, f1OfDrop, hnd],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · cases r with
    | zero =>
      have heq : f1Piece (f1ToDrop 0 (f1ZCoordY a)) 0 = fun q : F1PhasePt => q.1 a := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [heq]
      refine ⟨fun q _ => ((ContinuousLinearMap.proj a).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q, fun _ _ _ _ => by simp⟩
    | succ r =>
      have heq : f1Piece (f1ToDrop 0 (f1ZCoordY a)) (r + 1) = fun _ => (0 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [heq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · by_cases hKe : K.Nonempty
    · obtain ⟨q0, _, hmax⟩ := hK.exists_isMaxOn hKe
        (((continuous_apply a).comp continuous_fst).norm).continuousOn
      refine ⟨‖q0.1 a‖, 1, norm_nonneg _, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero =>
        change ‖f1ZCoordY a 0 q.1 q.2‖ ≤ _
        simp only [f1ZCoordY, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero,
          f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
        exact hmax hq
      | succ r =>
        have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have htn : (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
        change ‖f1ZCoordY a ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _
        simp only [f1ZCoordY, f1OfDrop, hle, ↓reduceIte, htn, f1DropQ0, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, norm_zero]
        positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hKe; subst hKe
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private theorem g5d_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hD := (hF1.1 U m n n (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop n Q) hP.2 hQ.2 hQ.2).2.2.2
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ m + n := (by omega); simp [f1ZProd, f1OfDrop, hnd],
    hD.1, hD.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · have heq : f1Piece (f1ToDrop (m + n) (f1ZProd m n P Q)) r =
        f1Piece (f1DropProd (f1ToDrop m P) (f1ToDrop n Q)) r := by
      funext z; have hle : m + n - (r : ℤ) ≤ m + n := by omega
      simp [f1Piece, f1ToDrop, f1ZProd, f1OfDrop, hle]
    rw [heq]; exact hD.2.2.1 r
  · obtain ⟨M, A, hM, hA, hG⟩ := hD.2.2.2 K hK hKU
    refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    have htn : (m + n - (m + n - (r : ℤ))).toNat = r := by omega
    change ‖f1ZProd m n P Q (m + n - (r : ℤ)) q.1 q.2‖ ≤ _
    simp only [f1ZProd, f1OfDrop, hle, ↓reduceIte, htn]; exact hG r q hq

private theorem g5d_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m1 m2 m3 : ℤ} {U : Set F1PhasePt} {X Y Z : F1ZSym}
    (hX : f1ZIsAnalytic m1 U X) (hY : f1ZIsAnalytic m2 U Y) (hZ : f1ZIsAnalytic m3 U Z) :
    f1ZEqOn U (f1ZProd (m1 + m2) m3 (f1ZProd m1 m2 X Y) Z)
      (f1ZProd m1 (m2 + m3) X (f1ZProd m2 m3 Y Z)) := by
  intro d q hq
  have hD := (hF1.1 U m1 m2 m3 (f1ToDrop m1 X) (f1ToDrop m2 Y) (f1ToDrop m3 Z) hX.2 hY.2 hZ.2).2.2.1
  have h12 : f1ToDrop (m1 + m2) (f1ZProd m1 m2 X Y) = f1DropProd (f1ToDrop m1 X) (f1ToDrop m2 Y) := by
    funext r y p; have hle : m1 + m2 - (r : ℤ) ≤ m1 + m2 := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  have h23 : f1ToDrop (m2 + m3) (f1ZProd m2 m3 Y Z) = f1DropProd (f1ToDrop m2 Y) (f1ToDrop m3 Z) := by
    funext r y p; have hle : m2 + m3 - (r : ℤ) ≤ m2 + m3 := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  change f1OfDrop ((m1 + m2) + m3) (f1DropProd (f1ToDrop (m1 + m2) (f1ZProd m1 m2 X Y)) (f1ToDrop m3 Z)) d q.1 q.2 =
    f1OfDrop (m1 + (m2 + m3)) (f1DropProd (f1ToDrop m1 X) (f1ToDrop (m2 + m3) (f1ZProd m2 m3 Y Z))) d q.1 q.2
  rw [h12, h23]; unfold f1OfDrop; rw [add_assoc m1 m2 m3]
  split_ifs with hd
  · exact hD _ q hq
  · rfl

private theorem g5d_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {n : ℤ} {U : Set F1PhasePt} {X : F1ZSym} (hX : f1ZIsAnalytic n U X) :
    f1ZEqOn U (f1ZProd 0 n f1ZOne X) X := by
  intro d q hq
  have hD := (hF1.1 U n n n (f1ToDrop n X) (f1ToDrop n X) (f1ToDrop n X) hX.2 hX.2 hX.2).1
  have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  unfold f1ZProd f1OfDrop; rw [zero_add]
  split_ifs with hd
  · rw [h1]; have hsub : n - ((n - d).toNat : ℤ) = d := by omega
    have h := hD (n - d).toNat q hq; simp only [f1ToDrop] at h; rw [hsub] at h; exact h
  · exact (hX.1 d (by omega) q hq).symm

private theorem g5d_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {n : ℤ} {U : Set F1PhasePt} {X : F1ZSym} (hX : f1ZIsAnalytic n U X) :
    f1ZEqOn U (f1ZProd n 0 X f1ZOne) X := by
  intro d q hq
  have hD := (hF1.1 U n n n (f1ToDrop n X) (f1ToDrop n X) (f1ToDrop n X) hX.2 hX.2 hX.2).2.1
  have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  unfold f1ZProd f1OfDrop; rw [add_zero]
  split_ifs with hd
  · rw [h1]; have hsub : n - ((n - d).toNat : ℤ) = d := by omega
    have h := hD (n - d).toNat q hq; simp only [f1ToDrop] at h; rw [hsub] at h; exact h
  · exact (hX.1 d (by omega) q hq).symm

private theorem g5d_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hD := hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ m := (by omega); simp [f1ZAdjoint, f1OfDrop, hnd],
    hD.1.1, hD.1.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · have heq : f1Piece (f1ToDrop m (f1ZAdjoint m P)) r = f1Piece (f1DropAdjoint (f1ToDrop m P)) r := by
      funext z; have hle : m - (r : ℤ) ≤ m := by omega
      simp [f1Piece, f1ToDrop, f1ZAdjoint, f1OfDrop, hle]
    rw [heq]; exact hD.1.2.2.1 r
  · obtain ⟨M, A, hM, hA', hG⟩ := hD.1.2.2.2 K hK hKU
    refine ⟨M, A, hM, hA', fun r q hq => ?_⟩
    have hle : m - (r : ℤ) ≤ m := by omega
    have htn : (m - (m - (r : ℤ))).toNat = r := by omega
    change ‖f1ZAdjoint m P (m - (r : ℤ)) q.1 q.2‖ ≤ _
    simp only [f1ZAdjoint, f1OfDrop, hle, ↓reduceIte, htn]; exact hG r q hq

private theorem g5d_f1ZAdjoint_props (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 P) ∧
    f1ZEqOn U (f1ZAdjoint 0 (f1ZAdjoint 0 P)) P := by
  have hOU := hP.1.2.1
  have hD := hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.1.2 hP.1.2
  have hA := g5d_f1ZAdjoint_analytic hF1 hP.1
  have hInv : f1ZEqOn U (f1ZAdjoint 0 (f1ZAdjoint 0 P)) P := by
    intro d q hq
    by_cases hd : d ≤ 0
    · have hEqTo : f1ToDrop 0 (f1ZAdjoint 0 P) = f1DropAdjoint (f1ToDrop 0 P) := by
        funext r y p; simp [f1ToDrop, f1ZAdjoint, f1OfDrop]
      have hL : f1ZAdjoint 0 (f1ZAdjoint 0 P) d q.1 q.2 =
          f1DropAdjoint (f1ToDrop 0 (f1ZAdjoint 0 P)) (0 - d).toNat q.1 q.2 := by
        simp [f1ZAdjoint, f1OfDrop, hd]
      rw [hL, hEqTo]
      have h := hD.2.2.1 (0 - d).toNat q hq
      have hsub : (0 : ℤ) - ((0 - d).toNat : ℤ) = d := by omega
      change f1DropAdjoint (f1DropAdjoint (f1ToDrop 0 P)) (0 - d).toNat q.1 q.2 = P d q.1 q.2
      rw [h]; simp only [f1ToDrop]; rw [hsub]
    · have h0 : f1ZAdjoint 0 (f1ZAdjoint 0 P) d q.1 q.2 = 0 := by simp [f1ZAdjoint, f1OfDrop, hd]
      exact h0.trans (hP.1.1 d (by omega) q hq).symm
  have hFirst : f1FirstUnitClass U (f1ZAdjoint 0 P) := by
    refine ⟨hA.1, fun q hq => ?_⟩
    change f1DropAdjoint (f1ToDrop 0 P) 0 q.1 q.2 = 1
    rw [hD.2.2.2.2.1 q hq]; simpa [f1ToDrop] using hP.2.1.2 q hq
  refine ⟨⟨hA, hFirst, ?_, ?_⟩, hInv⟩
  · intro d q hq; exact (g5d_f1ZProd_congr hOU 0 0 hInv (fun _ _ _ => rfl) d q hq).trans (hP.2.2.2 d q hq)
  · intro d q hq; exact (g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hInv d q hq).trans (hP.2.2.1 d q hq)

private theorem g5d_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have hD := hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2
  have hToP : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    funext r y p; have hle : m - (r : ℤ) ≤ m := by omega
    simp [f1ToDrop, f1ZAdjoint, f1OfDrop, hle]
  have hToQ : f1ToDrop n (f1ZAdjoint n Q) = f1DropAdjoint (f1ToDrop n Q) := by
    funext r y p; have hle : n - (r : ℤ) ≤ n := by omega
    simp [f1ToDrop, f1ZAdjoint, f1OfDrop, hle]
  have hToPQ : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    funext r y p; have hle : m + n - (r : ℤ) ≤ m + n := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  intro d q hq
  change f1OfDrop (m + n) (f1DropAdjoint (f1ToDrop (m + n) (f1ZProd m n P Q))) d q.1 q.2 =
    f1OfDrop (n + m) (f1DropProd (f1ToDrop n (f1ZAdjoint n Q)) (f1ToDrop m (f1ZAdjoint m P))) d q.1 q.2
  rw [hToPQ, hToP, hToQ, add_comm n m]
  unfold f1OfDrop
  split_ifs with hd
  · exact hD.2.2.2.1 (m + n - d).toNat q hq
  · rfl

private theorem g5d_normUnit_mul (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {A B : F1ZSym}
    (hA : g5IsNormalizedUnitary U A) (hB : g5IsNormalizedUnitary U B) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 A B) := by
  have hOU := hA.1.2.1
  have hAs := (g5d_f1ZAdjoint_props hF1 hA).1
  have hBs := (g5d_f1ZAdjoint_props hF1 hB).1
  have hAB : f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) := by simpa using g5d_f1ZProd_analytic hF1 hA.1 hB.1
  have hABs : f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) := by
    simpa using g5d_f1ZAdjoint_prod hF1 hA.1 hB.1
  have hFirst : f1FirstUnitClass U (f1ZProd 0 0 A B) := by
    refine ⟨hAB.1, fun q hq => ?_⟩
    simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, hA.2.1.2 q hq, hB.2.1.2 q hq]
  refine ⟨hAB, hFirst, ?_, ?_⟩
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) (f1ZProd 0 0 A B) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 hABs (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) d q.1 q.2 := by
          simpa using g5d_f1ZProd_assoc hF1 hBs.1 hAs.1 hAB d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 A) A) B) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
            (fun e z hz => by simpa using (g5d_f1ZProd_assoc hF1 hAs.1 hA.1 hB.1 e z hz).symm) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZProd 0 0 f1ZOne B) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
            (g5d_f1ZProd_congr hOU 0 0 hA.2.2.1 (fun _ _ _ => rfl)) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 B) B d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (g5d_f1ZProd_one_left hF1 hB.1) d q hq
      _ = f1ZOne d q.1 q.2 := hB.2.2.1 d q hq
  · intro d q hq
    calc f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B)) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hABs d q hq
      _ = f1ZProd 0 0 A (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) d q.1 q.2 := by
          simpa using g5d_f1ZProd_assoc hF1 hA.1 hB.1 (by simpa using g5d_f1ZProd_analytic hF1 hBs.1 hAs.1) d q hq
      _ = f1ZProd 0 0 A (f1ZProd 0 0 (f1ZProd 0 0 B (f1ZAdjoint 0 B)) (f1ZAdjoint 0 A)) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
            (fun e z hz => by simpa using (g5d_f1ZProd_assoc hF1 hB.1 hBs.1 hAs.1 e z hz).symm) d q hq
      _ = f1ZProd 0 0 A (f1ZProd 0 0 f1ZOne (f1ZAdjoint 0 A)) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
            (g5d_f1ZProd_congr hOU 0 0 hB.2.2.2 (fun _ _ _ => rfl)) d q hq
      _ = f1ZProd 0 0 A (f1ZAdjoint 0 A) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (g5d_f1ZProd_one_left hF1 hAs.1) d q hq
      _ = f1ZOne d q.1 q.2 := hA.2.2.2 d q hq

private theorem g5d_ad_comp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {A B P : F1ZSym}
    (hA : g5IsNormalizedUnitary U A) (hB : g5IsNormalizedUnitary U B) (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (g5Ad A m (g5Ad B m P)) (g5Ad (f1ZProd 0 0 A B) m P) := by
  have hOU := hA.1.2.1
  have hAs := (g5d_f1ZAdjoint_props hF1 hA).1
  have hBs := (g5d_f1ZAdjoint_props hF1 hB).1
  have hBP : f1ZIsAnalytic m U (f1ZProd 0 m B P) := by simpa using g5d_f1ZProd_analytic hF1 hB.1 hP
  have hAB : f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) := by simpa using g5d_f1ZProd_analytic hF1 hA.1 hB.1
  have hABs : f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) := by
    simpa using g5d_f1ZAdjoint_prod hF1 hA.1 hB.1
  intro d q hq
  unfold g5Ad
  calc f1ZProd m 0 (f1ZProd 0 m A (f1ZProd m 0 (f1ZProd 0 m B P) (f1ZAdjoint 0 B))) (f1ZAdjoint 0 A) d q.1 q.2
      = f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m A (f1ZProd 0 m B P)) (f1ZAdjoint 0 B)) (f1ZAdjoint 0 A) d q.1 q.2 :=
        g5d_f1ZProd_congr hOU m 0 (fun e z hz => by simpa using (g5d_f1ZProd_assoc hF1 hA.1 hBP hBs.1 e z hz).symm)
          (fun _ _ _ => rfl) d q hq
    _ = f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 A B) P) (f1ZAdjoint 0 B)) (f1ZAdjoint 0 A) d q.1 q.2 :=
        g5d_f1ZProd_congr hOU m 0 (g5d_f1ZProd_congr hOU m 0
          (fun e z hz => by simpa using (g5d_f1ZProd_assoc hF1 hA.1 hB.1 hP e z hz).symm) (fun _ _ _ => rfl))
          (fun _ _ _ => rfl) d q hq
    _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 A B) P) (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A)) d q.1 q.2 := by
        simpa using g5d_f1ZProd_assoc hF1 (by simpa using g5d_f1ZProd_analytic hF1 hAB hP) hBs.1 hAs.1 d q hq
    _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 A B) P) (f1ZAdjoint 0 (f1ZProd 0 0 A B)) d q.1 q.2 :=
        g5d_f1ZProd_congr hOU m 0 (fun _ _ _ => rfl) (fun e z hz => (hABs e z hz).symm) d q hq

private theorem g5d_ad_invert (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P A B : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hA : f1ZIsAnalytic m U A)
    (hEq : f1ZEqOn U B (g5Ad P m A)) :
    f1ZEqOn U A (g5Ad (f1ZAdjoint 0 P) m B) := by
  have hOU := hP.1.2.1
  have ⟨hPs, hPss⟩ := g5d_f1ZAdjoint_props hF1 hP
  have hPA : f1ZIsAnalytic m U (f1ZProd 0 m P A) := by simpa using g5d_f1ZProd_analytic hF1 hP.1 hA
  have hStep : f1ZEqOn U (f1ZProd 0 m (f1ZAdjoint 0 P) B) (f1ZProd m 0 A (f1ZAdjoint 0 P)) := by
    intro d q hq
    calc f1ZProd 0 m (f1ZAdjoint 0 P) B d q.1 q.2
        = f1ZProd 0 m (f1ZAdjoint 0 P) (f1ZProd m 0 (f1ZProd 0 m P A) (f1ZAdjoint 0 P)) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 m (fun _ _ _ => rfl) hEq d q hq
      _ = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 P) (f1ZProd 0 m P A)) (f1ZAdjoint 0 P) d q.1 q.2 := by
          simpa using (g5d_f1ZProd_assoc hF1 hPs.1 hPA hPs.1 d q hq).symm
      _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (f1ZAdjoint 0 P) P) A) (f1ZAdjoint 0 P) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU m 0
            (fun e z hz => by simpa using (g5d_f1ZProd_assoc hF1 hPs.1 hP.1 hA e z hz).symm)
            (fun _ _ _ => rfl) d q hq
      _ = f1ZProd m 0 (f1ZProd 0 m f1ZOne A) (f1ZAdjoint 0 P) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU m 0 (g5d_f1ZProd_congr hOU 0 m hP.2.2.1 (fun _ _ _ => rfl))
            (fun _ _ _ => rfl) d q hq
      _ = f1ZProd m 0 A (f1ZAdjoint 0 P) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU m 0 (g5d_f1ZProd_one_left hF1 hA) (fun _ _ _ => rfl) d q hq
  intro d q hq
  unfold g5Ad
  calc A d q.1 q.2
      = f1ZProd m 0 A f1ZOne d q.1 q.2 := (g5d_f1ZProd_one_right hF1 hA d q hq).symm
    _ = f1ZProd m 0 A (f1ZProd 0 0 (f1ZAdjoint 0 P) P) d q.1 q.2 :=
        g5d_f1ZProd_congr hOU m 0 (fun _ _ _ => rfl) (fun e z hz => (hP.2.2.1 e z hz).symm) d q hq
    _ = f1ZProd m 0 (f1ZProd m 0 A (f1ZAdjoint 0 P)) P d q.1 q.2 := by
        simpa using (g5d_f1ZProd_assoc hF1 hA hPs.1 hP.1 d q hq).symm
    _ = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 P) B) (f1ZAdjoint 0 (f1ZAdjoint 0 P)) d q.1 q.2 :=
        g5d_f1ZProd_congr hOU m 0 (fun e z hz => (hStep e z hz).symm)
          (fun e z hz => (hPss e z hz).symm) d q hq

private theorem g5d_ad_eq_imp_unit_eq
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (_hUsect : U ⊆ f1ConicSector)
    {A B : F1ZSym} (hA : g5IsNormalizedUnitary U A) (hB : g5IsNormalizedUnitary U B)
    (hAd : ∀ a : Fin 3, f1ZEqOn U (g5Ad A 0 (f1ZCoordY a)) (g5Ad B 0 (f1ZCoordY a))) :
    f1ZEqOn U A B := by
  have ⟨hBs, _⟩ := g5d_f1ZAdjoint_props hF1 hB
  set W := f1ZProd 0 0 (f1ZAdjoint 0 B) A
  have hW : g5IsNormalizedUnitary U W := g5d_normUnit_mul hF1 hBs hA
  have hcomm : ∀ a : Fin 3, f1ZEqOn U (f1ZProd 0 0 W (f1ZCoordY a)) (f1ZProd 0 0 (f1ZCoordY a) W) := by
    intro a
    have hyA := g5d_f1ZIsAnalytic_coordY a hOU hCU
    have hAd1 : f1ZEqOn U (g5Ad W 0 (f1ZCoordY a)) (f1ZCoordY a) := by
      intro d q hq
      have h1 := (g5d_ad_comp hF1 hBs hA hyA d q hq).symm
      have h2 : g5Ad (f1ZAdjoint 0 B) 0 (g5Ad A 0 (f1ZCoordY a)) d q.1 q.2 =
          g5Ad (f1ZAdjoint 0 B) 0 (g5Ad B 0 (f1ZCoordY a)) d q.1 q.2 :=
        g5d_f1ZProd_congr hOU 0 0
          (g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (hAd a)) (fun _ _ _ => rfl) d q hq
      have h3 := (g5d_ad_invert hF1 hB hyA (fun _ _ _ => rfl) d q hq).symm
      exact h1.trans (h2.trans h3)
    have hWy : f1ZIsAnalytic 0 U (f1ZProd 0 0 W (f1ZCoordY a)) := by
      simpa using g5d_f1ZProd_analytic hF1 hW.1 hyA
    have hWs := (g5d_f1ZAdjoint_props hF1 hW).1
    intro d q hq
    calc f1ZProd 0 0 W (f1ZCoordY a) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 W (f1ZCoordY a)) f1ZOne d q.1 q.2 :=
          (g5d_f1ZProd_one_right hF1 hWy d q hq).symm
      _ = f1ZProd 0 0 (f1ZProd 0 0 W (f1ZCoordY a)) (f1ZProd 0 0 (f1ZAdjoint 0 W) W) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (fun e z hz => (hW.2.2.1 e z hz).symm) d q hq
      _ = f1ZProd 0 0 (g5Ad W 0 (f1ZCoordY a)) W d q.1 q.2 := by
          simpa [g5Ad] using (g5d_f1ZProd_assoc hF1 hWy hWs.1 hW.1 d q hq).symm
      _ = f1ZProd 0 0 (f1ZCoordY a) W d q.1 q.2 :=
          g5d_f1ZProd_congr hOU 0 0 hAd1 (fun _ _ _ => rfl) d q hq
  have hW1 : f1ZEqOn U W f1ZOne := hF8.2.2.2.2.1.1 U W
    ⟨hW.1.2.1, hW.1.2.2.1, hW.1.1, hW.1.2.2.2.1⟩ hW.2.1
    (fun a d q hq => sub_eq_zero.mpr (hcomm a d q hq))
  intro d q hq
  calc A d q.1 q.2
      = f1ZProd 0 0 f1ZOne A d q.1 q.2 := (g5d_f1ZProd_one_left hF1 hA.1 d q hq).symm
    _ = f1ZProd 0 0 (f1ZProd 0 0 B (f1ZAdjoint 0 B)) A d q.1 q.2 :=
        g5d_f1ZProd_congr hOU 0 0 (fun e z hz => (hB.2.2.2 e z hz).symm) (fun _ _ _ => rfl) d q hq
    _ = f1ZProd 0 0 B W d q.1 q.2 := by
        simpa [W] using g5d_f1ZProd_assoc hF1 hB.1 hBs.1 hA.1 d q hq
    _ = f1ZProd 0 0 B f1ZOne d q.1 q.2 :=
        g5d_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hW1 d q hq
    _ = B d q.1 q.2 := g5d_f1ZProd_one_right hF1 hB.1 d q hq

private theorem g5d_f1ZConj_one : f1ZConj f1ZOne = f1ZOne := by
  funext d y p
  unfold f1ZConj f1ZOne f1OfDrop f1DropOne
  split_ifs <;> simp

private theorem g5d_normUnit_conj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {T : F1ZSym}
    (hT : g5IsNormalizedUnitary U T) : g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj T) := by
  have hOU' := g5d_conjPhaseSet_open hT.1.2.1
  have hTA' := g5d_f1ZIsAnalytic_conj hT.1
  have hFirst' : f1FirstUnitClass (f1ConjPhaseSet U) (f1ZConj T) :=
    ⟨hTA'.1, fun q hq => by
      change star (T 0 (conjVec q.1) (conjVec q.2)) = 1
      rw [hT.2.1.2 (conjVec q.1, conjVec q.2) hq, star_one]⟩
  have hTsA : f1ZIsAnalytic 0 U (f1ZAdjoint 0 T) := g5d_f1ZAdjoint_analytic hF1 hT.1
  have hAdEq := g5d_f1ZConj_adjoint hT.1
  refine ⟨hTA', hFirst', ?_, ?_⟩
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (f1ZConj T)) (f1ZConj T) d q.1 q.2
        = f1ZProd 0 0 (f1ZConj (f1ZAdjoint 0 T)) (f1ZConj T) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU' 0 0 (fun e z hz => (hAdEq e z hz).symm) (fun _ _ _ => rfl) d q hq
      _ = f1ZConj (f1ZProd 0 0 (f1ZAdjoint 0 T) T) d q.1 q.2 :=
          (g5d_f1ZConj_prod hTsA hT.1 d q hq).symm
      _ = f1ZConj f1ZOne d q.1 q.2 := by
          change star (f1ZProd 0 0 (f1ZAdjoint 0 T) T d (conjVec q.1) (conjVec q.2)) = _
          rw [hT.2.2.1 d (conjVec q.1, conjVec q.2) hq]; rfl
      _ = f1ZOne d q.1 q.2 := by rw [g5d_f1ZConj_one]
  · intro d q hq
    calc f1ZProd 0 0 (f1ZConj T) (f1ZAdjoint 0 (f1ZConj T)) d q.1 q.2
        = f1ZProd 0 0 (f1ZConj T) (f1ZConj (f1ZAdjoint 0 T)) d q.1 q.2 :=
          g5d_f1ZProd_congr hOU' 0 0 (fun _ _ _ => rfl) (fun e z hz => (hAdEq e z hz).symm) d q hq
      _ = f1ZConj (f1ZProd 0 0 T (f1ZAdjoint 0 T)) d q.1 q.2 :=
          (g5d_f1ZConj_prod hT.1 hTsA d q hq).symm
      _ = f1ZConj f1ZOne d q.1 q.2 := by
          change star (f1ZProd 0 0 T (f1ZAdjoint 0 T) d (conjVec q.1) (conjVec q.2)) = _
          rw [hT.2.2.2 d (conjVec q.1, conjVec q.2) hq]; rfl
      _ = f1ZOne d q.1 q.2 := by rw [g5d_f1ZConj_one]

/-! ### Part 2: Concrete Nontrivial Witness Helpers (`g5ExpInvP0`) -/

private theorem g5d_conicSector_open_conic :
    IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd),
    fun _ hq _ hc => mul_ne_zero hc hq⟩

private theorem g5d_expInvP0_analytic (c : ℂ) :
    f1ZIsAnalytic 0 f1ConicSector (g5ExpInvP0 c) := by
  have ⟨hO, hC⟩ := g5d_conicSector_open_conic
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ 0 := (by omega); simp [g5ExpInvP0, hnd],
    hO, hC, fun r => ?_, fun K hK hKs => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r =
        fun q : F1PhasePt => ((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [hEq]
    refine ⟨fun q hq => analyticAt_const.mul
        ((analyticAt_const.div (((ContinuousLinearMap.proj 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q) hq).pow r),
      fun q _ s _ => ?_⟩
    change ((r.factorial : ℂ))⁻¹ * (c / (s * q.2 0)) ^ r =
      s ^ ((0 : ℤ) - (r : ℤ)) * (((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r)
    rw [div_mul_eq_div_div, div_pow, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  · by_cases hKe : K.Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hKe
        ((((continuous_apply 0).comp continuous_snd).norm).continuousOn)
      have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKs hq0)
      refine ⟨1, max 1 (‖c‖ / ‖q0.2 0‖), zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun r q hq => ?_⟩
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
      change ‖g5ExpInvP0 c ((0 : ℤ) - (r : ℤ)) q.1 q.2‖ ≤ _
      simp only [g5ExpInvP0, hle, ↓reduceIte, htn, norm_mul, norm_inv, Complex.norm_natCast,
        norm_pow, norm_div]
      have hinv_le : ((r.factorial : ℝ))⁻¹ ≤ (r.factorial : ℝ) := by
        have hf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        exact (inv_le_one_of_one_le₀ hf).trans hf
      have hdiv_le : ‖c‖ / ‖q.2 0‖ ≤ max 1 (‖c‖ / ‖q0.2 0‖) :=
        (div_le_div_of_nonneg_left (norm_nonneg c) hpos (hmin hq)).trans (le_max_right _ _)
      calc ((r.factorial : ℝ))⁻¹ * (‖c‖ / ‖q.2 0‖) ^ r
          ≤ (r.factorial : ℝ) * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r :=
            mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hdiv_le r) (by positivity) (by positivity)
        _ = 1 * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r * (r.factorial : ℝ) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKe; subst hKe
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private theorem g5d_expInvP0_dir_zero (c : ℂ) (r : ℕ) {v : F1PhasePt} (hv : v.2 0 = 0) :
    Set.EqOn (fun q => fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q v)
      (fun _ => 0) f1ConicSector := by
  intro q hq
  let emb : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
  have hdiff : DifferentiableAt ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q :=
    ((g5d_expInvP0_analytic c).2.2.2.1 r).1 q hq |>.differentiableAt
  have h1 : HasFDerivAt (fun t : ℂ => q + t • v) emb 0 := by
    have heq : (fun t : ℂ => q + t • v) = fun t => emb t + q := by
      funext t; simp [emb, add_comm]
    rw [heq]
    have h := (emb.hasFDerivAt (x := (0 : ℂ))).fun_add (hasFDerivAt_const (𝕜 := ℂ) q (0 : ℂ))
    rwa [add_zero] at h
  have hcomp : HasFDerivAt (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v))
      ((fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q).comp emb) 0 := by
    have hdiff' : HasFDerivAt (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)
        (fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q) (q + (0 : ℂ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff'.comp (0 : ℂ) h1
  have hzero : HasFDerivAt (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v))
      (0 : ℂ →L[ℂ] ℂ) 0 := by
    have heq : (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v)) =
        fun _ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r q := by
      funext t; simp [f1Piece, f1ToDrop, g5ExpInvP0, hv]
    rw [heq]; exact hasFDerivAt_const (𝕜 := ℂ) _ 0
  have hEq := hcomp.unique hzero
  have happ := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hEq
  simpa [emb] using happ

private theorem g5d_expInvP0_algebra (c c1 c2 : ℂ) :
    f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne ∧
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) ∧
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 c1) (g5ExpInvP0 c2)) (g5ExpInvP0 (c1 + c2)) ∧
    g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 c) := by
  have hO := g5d_conicSector_open_conic.1
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g f1ConicSector → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f)
        ((fun h z => fderiv ℂ h z v)^[k] g) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro f g h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hf)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev), fderiv_const_apply]; rfl
  have hIterY0 : ∀ (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
      Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
    intro a r α hα
    by_cases h0 : α 0 ≠ 0
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (g5d_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
    · by_cases h1 : α 1 ≠ 0
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have h0' : α 0 = 0 := not_not.mp h0
        unfold f1IterY; rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
        exact hDirZero _ (α 2) (hDirZero _ k1 (g5d_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
      · have h0' : α 0 = 0 := not_not.mp h0
        have h1' : α 1 = 0 := not_not.mp h1
        have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
        exact hDirZero _ k2 (g5d_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)
  have h0 : f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne := by
    intro d q _
    unfold g5ExpInvP0 f1ZOne f1OfDrop f1DropOne
    split_ifs with h1 h2
    · rw [h2]; simp
    · have hne : (-d).toNat ≠ 0 := by omega
      simp [zero_div, zero_pow hne]
    · rfl
  have hadj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      set k := (0 - d).toNat
      have hneg_eq : ∀ r : ℕ, Set.EqOn (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))
          (f1Piece (f1ToDrop 0 (g5ExpInvP0 (-c))) r) f1ConicSector := by
        intro r z _
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
        simp only [f1NegMom, f1Piece, f1ToDrop, g5ExpInvP0, hle, ↓reduceIte, htn, Pi.neg_apply]
        rw [div_neg, ← neg_div]
      rw [Finset.sum_eq_single k]
      · have hEq := hneg_eq k hq
        have hdk : (0 : ℤ) - (k : ℤ) = d := by omega
        change f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) k))) q) =
          g5ExpInvP0 (-c) d q.1 q.2
        rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]; rw [hEq]
        change g5ExpInvP0 (-c) ((0 : ℤ) - (k : ℤ)) q.1 q.2 = g5ExpInvP0 (-c) d q.1 q.2; rw [hdk]
      · intro r hr hne
        have hrlt : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - r := by have := Finset.mem_range.mp ha0; omega
        have ha1' : a1 ≤ k - r - a0 := by have := Finset.mem_range.mp ha1; omega
        have hlen : (![a0, a1, k - r - a0 - a1] 0) + (![a0, a1, k - r - a0 - a1] 1) +
            (![a0, a1, k - r - a0 - a1] 2) ≠ 0 := by simp; omega
        have hYeq : Set.EqOn (f1IterY ![a0, a1, k - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)))
            (fun _ => 0) f1ConicSector := fun z hz =>
          (hDirCongr _ _ (hDirCongr _ _ (hDirCongr _ _ (hneg_eq r))) hz).trans (hIterY0 (-c) r _ hlen hz)
        have hPz := hDirZero (0, Pi.single 2 1) (k - r - a0 - a1)
          (hDirZero (0, Pi.single 1 1) a1 (hDirZero (0, Pi.single 0 1) a0 hYeq)) hq
        change ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1]
            (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))) q = 0
        rw [show f1IterP ![a0, a1, k - r - a0 - a1] _ q = 0 from hPz, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    · simp [g5ExpInvP0, hd]
  have hprod : ∀ a b : ℂ, f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 a) (g5ExpInvP0 b))
      (g5ExpInvP0 (a + b)) := by
    intro a b d q hq
    unfold f1ZProd f1OfDrop; rw [zero_add]
    split_ifs with hd
    · set k := (0 - d).toNat
      unfold f1DropProd
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (∑ s ∈ Finset.range (k + 1 - r),
            f1MultiSum (k - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 b)) s) (q.1, q.2)) =
          ((r.factorial : ℂ))⁻¹ * (a / q.2 0) ^ r *
            (((k - r).factorial : ℂ))⁻¹ * (b / q.2 0) ^ (k - r) := by
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.sum_eq_single (k - r)]
        · rw [Nat.sub_self]
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, g5ExpInvP0]; ring
        · intro s hs hne
          have hsk : s < k - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ k - r - s := by have := Finset.mem_range.mp ha0; omega
          have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
          have hlen : (![a0, a1, k - r - s - a0 - a1] 0) + (![a0, a1, k - r - s - a0 - a1] 1) +
              (![a0, a1, k - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
          dsimp only; rw [hIterY0 b s _ hlen hq, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      rw [Finset.sum_congr rfl hterm]
      simp only [g5ExpInvP0, hd, ↓reduceIte]
      change _ = ((k.factorial : ℂ))⁻¹ * ((a + b) / q.2 0) ^ k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hkf
      rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul, add_div, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (k.factorial : ℂ) = (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hrk).symm
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      rw [hch]; field_simp [hrf, hkrf]
    · simp [g5ExpInvP0, hd]
  refine ⟨h0, hadj, hprod c1 c2, g5d_expInvP0_analytic c,
    ⟨(g5d_expInvP0_analytic c).1, fun q _ => by simp [g5ExpInvP0]⟩, ?_, ?_⟩
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 c) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 (-c)) (g5ExpInvP0 c) d q.1 q.2 :=
          g5d_f1ZProd_congr hO 0 0 hadj (fun _ _ _ => rfl) d q hq
      _ = g5ExpInvP0 (-c + c) d q.1 q.2 := hprod (-c) c d q hq
      _ = f1ZOne d q.1 q.2 := by rw [neg_add_cancel]; exact h0 d q hq
  · intro d q hq
    calc f1ZProd 0 0 (g5ExpInvP0 c) (f1ZAdjoint 0 (g5ExpInvP0 c)) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 c) (g5ExpInvP0 (-c)) d q.1 q.2 :=
          g5d_f1ZProd_congr hO 0 0 (fun _ _ _ => rfl) hadj d q hq
      _ = g5ExpInvP0 (c + -c) d q.1 q.2 := hprod c (-c) d q hq
      _ = f1ZOne d q.1 q.2 := by rw [add_neg_cancel]; exact h0 d q hq

private theorem g5d_expInvP0_g1Act (c : ℂ) (f : G1ModForm) (r : ℕ) (q : G1Q) (t : ℂ) :
    g1Act 0 (g5ExpInvP0 c) f r q t =
      ∑ r0 ∈ Finset.range (r + 1),
        (((r - r0).factorial : ℂ))⁻¹ * c ^ (r - r0) *
          t ^ (-((r - r0 : ℕ) : ℤ)) * f r0 q t := by
  have hO := g5d_conicSector_open_conic.1
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {g1 g2 : F1PhasePt → ℂ},
      Set.EqOn g1 g2 f1ConicSector → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g1)
        ((fun h z => fderiv ℂ h z v)^[k] g2) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro g1 g2 h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {g : F1PhasePt → ℂ},
      Set.EqOn g (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro g hg z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hg)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev), fderiv_const_apply]; rfl
  have _ := hDirCongr
  have hTay : ∀ (l h b0 b1 : ℕ),
      g1SymTaylorCoeff 0 (g5ExpInvP0 c) l h ![b0, b1] q =
        if h = 0 ∧ b0 = 0 ∧ b1 = 0 then ((l.factorial : ℂ))⁻¹ * c ^ l else 0 := by
    intro l h b0 b1
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ f1ConicSector := by simp [f1ConicSector]
    have hpiece : f1ZPiece (g5ExpInvP0 c) (0 - (l : ℤ)) = f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l := rfl
    unfold g1SymTaylorCoeff
    rw [hpiece]
    by_cases hcond : h = 0 ∧ b0 = 0 ∧ b1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hcond
      simp [f1Piece, f1ToDrop, g5ExpInvP0]
    · simp only [hcond, ↓reduceIte]
      have hval0 : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l))))
          (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
        by_cases hb1 : b1 ≠ 0
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb1
          rw [Function.iterate_succ_apply]
          exact hDirZero _ h (hDirZero _ b0 (hDirZero _ k
            (g5d_expInvP0_dir_zero c l (v := (0, Pi.single 2 1)) (by simp)))) hpt
        · push Not at hb1; subst hb1; rw [Function.iterate_zero_apply]
          by_cases hb0 : b0 ≠ 0
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
            rw [Function.iterate_succ_apply]
            exact hDirZero _ h (hDirZero _ k
              (g5d_expInvP0_dir_zero c l (v := (0, Pi.single 1 1)) (by simp))) hpt
          · push Not at hb0; subst hb0; rw [Function.iterate_zero_apply]
            have hh : h ≠ 0 := by intro h0; exact hcond ⟨h0, rfl, rfl⟩
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
            rw [Function.iterate_succ_apply]
            exact hDirZero _ k (g5d_expInvP0_dir_zero c l (v := (Pi.single 0 1, 0)) rfl) hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hval0, mul_zero]
  unfold g1Act
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  have hr0r : r0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
  rw [Finset.sum_eq_single (r - r0)]
  · have hsub : r + 1 - r0 - (r - r0) = 1 := by omega
    rw [hsub, Finset.sum_range_one]
    simp only [Nat.sub_zero, Finset.sum_range_one, Nat.sub_self]
    rw [hTay (r - r0) 0 0 0]
    simp [g1ModIterQ, g1ModPiece]
    ring
  · intro l hl hne
    have hlt : l < r - r0 := lt_of_le_of_ne (by have := Finset.mem_range.mp hl; omega) hne
    refine Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun b0 hb0 => ?_
    have hh' : h ≤ r - r0 - l := by have := Finset.mem_range.mp hh; omega
    have hb0' : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
    have hnot : ¬ (h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
    dsimp only
    rw [hTay l h b0 (r - r0 - l - h - b0)]
    simp [hnot]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

private theorem g5d_g1Tube_open_conic {V : Set G1Q} {rZ rTheta : ℝ}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrT : 0 < rTheta) :
    IsOpen (g1Tube V rZ rTheta) ∧ f1IsConic (g1Tube V rZ rTheta) := by
  have _ := hrZ; have _ := hrT
  refine ⟨?_, ?_⟩
  · have hP0 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hBaseCont : Continuous g1BaseQ := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    have hQ : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := hOV.preimage hBaseCont
    have hZ : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
      isOpen_lt (((continuous_apply 0).comp continuous_fst).norm) continuous_const
    have hCont1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((((continuous_apply 1).comp continuous_snd).continuousOn).div
        (((continuous_apply 0).comp continuous_snd).continuousOn) fun _ h => h).norm
    have hCont2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((((continuous_apply 2).comp continuous_snd).continuousOn).div
        (((continuous_apply 0).comp continuous_snd).continuousOn) fun _ h => h).norm
    have hT1 := hCont1.isOpen_inter_preimage hP0 (isOpen_Iio (a := rTheta))
    have hT2 := hCont2.isOpen_inter_preimage hP0 (isOpen_Iio (a := rTheta))
    have hEq : g1Tube V rZ rTheta =
        ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 1 / pt.2 0‖ < rTheta}) ∩
        ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 2 / pt.2 0‖ < rTheta}) ∩
        {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} := by
      ext pt; constructor
      · intro h; exact ⟨⟨⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩, h.2.1⟩, h.2.2.1⟩
      · intro h; exact ⟨h.1.1.1.1, h.1.2, h.2, h.1.1.1.2, h.1.1.2.2⟩
    rw [hEq]; exact ((hT1.inter hT2).inter hQ).inter hZ
  · intro pt hpt c hc
    refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
    · change ‖(c * pt.2 1) / (c * pt.2 0)‖ < rTheta; rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.1
    · change ‖(c * pt.2 2) / (c * pt.2 0)‖ < rTheta; rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.2

private theorem g5d_expInvP0_ad_y0_neg2 (c : ℂ) :
    let q0 : F1PhasePt := (0, ![1, 0, 0])
    q0 ∈ f1ConicSector ∧ g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
  intro q0
  have hO := g5d_conicSector_open_conic.1
  have hq0 : q0 ∈ f1ConicSector := by simp [q0, f1ConicSector]
  refine ⟨hq0, ?_⟩
  have hadj := (g5d_expInvP0_algebra c c c).2.1
  have hDY_y0 : ∀ (i : Fin 3) (q : F1PhasePt),
      f1DY i (fun z : F1PhasePt => z.1 0) q = if i = 0 then 1 else 0 := by
    intro i q
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    have hL : (fun z : F1PhasePt => z.1 0) = L := rfl
    rw [f1DY, hL, L.fderiv]; fin_cases i <;> simp [L]
  have hconst0 : ∀ (i : Fin 3) (k : ℕ) (val : ℂ) (z : F1PhasePt),
      (f1DY i)^[k] (fun _ : F1PhasePt => val) z = if k = 0 then val else 0 := by
    intro i k val; induction k with
    | zero => intro _; simp
    | succ k _ =>
      intro z; rw [Function.iterate_succ_apply]
      have h0 : f1DY i (fun _ : F1PhasePt => val) = fun _ => 0 := by
        funext w; unfold f1DY; rw [fderiv_const_apply]; rfl
      rw [h0]
      have hiter0 : ∀ (m : ℕ) (w : F1PhasePt), (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) w = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro w; rw [Function.iterate_succ_apply']
          have hfun : (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext ihm
          rw [hfun]; unfold f1DY; rw [fderiv_const_apply]; rfl
      simp [hiter0]
  have hIterY_y0 : ∀ (α : Fin 3 → ℕ) (q : F1PhasePt),
      f1IterY α (fun z : F1PhasePt => z.1 0) q =
        if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 0
        else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then 1 else 0 := by
    intro α q; unfold f1IterY
    cases h0 : α 0 with
    | zero =>
      rw [Function.iterate_zero_apply]
      cases h1 : α 1 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h2 : α 2 with
        | zero => simp
        | succ k2 =>
          rw [Function.iterate_succ_apply]
          have h2z : f1DY 2 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
          rw [h2z, hconst0]; simp
      | succ k1 =>
        rw [Function.iterate_succ_apply]
        have h1z : f1DY 1 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
        rw [h1z]
        have h10 : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10, hconst0]; simp
    | succ k0 =>
      rw [Function.iterate_succ_apply]
      have h01 : f1DY 0 (fun z : F1PhasePt => z.1 0) = fun _ => 1 := funext fun z => by simp [hDY_y0]
      rw [h01]
      cases k0 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h1 : α 1 with
        | zero =>
          rw [Function.iterate_zero_apply]
          cases h2 : α 2 with
          | zero => simp
          | succ k2 =>
            rw [Function.iterate_succ_apply]
            have h20 : f1DY 2 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
              funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
            rw [h20, hconst0]; simp
        | succ k1 =>
          rw [Function.iterate_succ_apply]
          have h10 : f1DY 1 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
            funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
          rw [h10]
          have h10' : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun z => by rw [hconst0]; split_ifs <;> rfl
          rw [h10', hconst0]; simp
      | succ k0' =>
        rw [Function.iterate_succ_apply]
        have h00 : f1DY 0 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
          funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
        rw [h00]
        have h00' : (f1DY 0)^[k0'] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h00']
        have h10' : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10', hconst0]; simp
  have hDP0_inv : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 = -c := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1 = fun q : F1PhasePt => c * (q.2 0)⁻¹ := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0, div_eq_mul_inv]
    rw [heq, f1DP]
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have h1 : HasFDerivAt (fun q : F1PhasePt => (L q)⁻¹) ((-(L q0 ^ 2)⁻¹) • L) q0 :=
      (hasDerivAt_inv (by simp [L, q0])).comp_hasFDerivAt q0 L.hasFDerivAt
    have h2 := h1.const_mul c
    change (fderiv ℂ (fun q => c * (L q)⁻¹) q0) (0, Pi.single 0 1) = -c
    rw [h2.fderiv]; simp [L, q0]
  have hDP0_one : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 = 0 := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0 = fun _ : F1PhasePt => (1 : ℂ) := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [heq, f1DP, fderiv_const_apply]; rfl
  have hAd_eq : g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 =
      f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 :=
    g5d_f1ZProd_congr hO 0 0 (fun _ _ _ => rfl) hadj (-2) q0 hq0
  rw [hAd_eq]
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g f1ConicSector → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f)
        ((fun h z => fderiv ℂ h z v)^[k] g) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro f g h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hf)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev), fderiv_const_apply]; rfl
  have hIterY0 : ∀ (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
      Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
    intro a r α hα
    by_cases h0 : α 0 ≠ 0
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (g5d_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
    · by_cases h1 : α 1 ≠ 0
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have h0' : α 0 = 0 := not_not.mp h0
        unfold f1IterY; rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
        exact hDirZero _ (α 2) (hDirZero _ k1 (g5d_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
      · have h0' : α 0 = 0 := not_not.mp h0
        have h1' : α 1 = 0 := not_not.mp h1
        have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
        exact hDirZero _ k2 (g5d_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)
  have houter : f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 =
      ∑ r ∈ Finset.range 3,
        f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(r : ℤ)) q0.1 q0.2 *
          g5ExpInvP0 (-c) (-((2 - r : ℕ) : ℤ)) q0.1 q0.2 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_eq_single (2 - r)]
    · rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    · intro s hs hne
      have hslt : s < 2 - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      have ha0' : a0 ≤ 2 - r - s := by have := Finset.mem_range.mp ha0; omega
      have ha1' : a1 ≤ 2 - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
      have hlen : (![a0, a1, 2 - r - s - a0 - a1] 0) + (![a0, a1, 2 - r - s - a0 - a1] 1) +
          (![a0, a1, 2 - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
      dsimp only; rw [hIterY0 (-c) s _ hlen hq0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [houter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hY0 : ∀ α : Fin 3 → ℕ, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) q0 = 0 := by
    intro α; unfold f1IterY
    have h0 : (f1DY 0)^[α 0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun z => by rw [hconst0]; split_ifs <;> rfl
    have h1 : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun z => by rw [hconst0]; split_ifs <;> rfl
    rw [h0, h1, hconst0]; split_ifs <;> rfl
  have hy0_piece0 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0 = fun z : F1PhasePt => z.1 0 := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hy0_piece1 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1 = fun _ : F1PhasePt => (0 : ℂ) := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hy0_piece2 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 2 = fun _ : F1PhasePt => (0 : ℂ) := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hP0 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) 0 q0.1 q0.2 = 0 := by
    simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, f1ZCoordY, f1DropQ0, q0]
  have hP1 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-1) q0.1 q0.2 = 0 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-1 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-1 : ℤ)).toNat = 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_zero, Nat.sub_self, zero_add]
    change f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) = 0
    simp only [f1MultiSum, Finset.sum_range_succ, Finset.sum_range_zero,
      hy0_piece0, hy0_piece1, hIterY_y0, hY0, f1MultiFact, f1IterP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]; norm_num; exact hDP0_one
  have hP2 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_zero, Nat.sub_self, zero_add]
    change (f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 2) q0)) +
      (f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0)) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 2) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) = -c
    simp only [f1MultiSum, Finset.sum_range_succ, Finset.sum_range_zero,
      hy0_piece0, hy0_piece1, hy0_piece2, hIterY_y0, hY0, f1MultiFact, f1IterP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]; norm_num; exact hDP0_inv
  have hE0 : g5ExpInvP0 (-c) 0 q0.1 q0.2 = 1 := by simp [g5ExpInvP0]
  norm_num at hP0 hP1 hP2 ⊢
  rw [hP0, hP1, hP2, hE0]; ring

private theorem g5d_f1ZIsAnalytic_shift {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set k : ℕ := (m' - m).toNat
  refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      have hEq : Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => (0 : ℂ)) U :=
        fun q hq => hP.1 (m' - r) hgt q hq
      exact ⟨fun q hq => (analyticAt_const (v := (0 : ℂ))).congr
          (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => (hEq hz).symm),
        fun q hq c hc => by rw [hEq (hP.2.2.1 q hq c hc), hEq hq, mul_zero]⟩
    · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      have hEq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - k) := by
        funext q; simp only [f1Piece, f1ToDrop, hsub]
      rw [hEq, hsub]
      exact hP.2.2.2.1 (r - k)
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M, max 1 A, hM, lt_of_lt_of_le zero_lt_one (le_max_left 1 A), fun r q hq => ?_⟩
    by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hP.1 (m' - r) hgt q (hKU hq), norm_zero]
      positivity
    · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hsub]
      calc ‖P (m - ((r - k : ℕ) : ℤ)) q.1 q.2‖
          ≤ M * A ^ (r - k) * ((r - k).factorial : ℝ) := hG (r - k) q hq
        _ ≤ M * (max 1 A) ^ r * (r.factorial : ℝ) := by
            have h1 : A ^ (r - k) ≤ (max 1 A) ^ (r - k) :=
              pow_le_pow_left₀ hA.le (le_max_right 1 A) _
            have h2 : (max 1 A) ^ (r - k) ≤ (max 1 A) ^ r :=
              pow_le_pow_right₀ (le_max_left 1 A) (Nat.sub_le r k)
            have h3 : ((r - k).factorial : ℝ) ≤ (r.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (Nat.sub_le r k)
            have h4 : M * A ^ (r - k) ≤ M * (max 1 A) ^ r :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hM
            exact mul_le_mul h4 h3 (Nat.cast_nonneg _) (by positivity)

private theorem g5d_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => ?_⟩
    have hp : P (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * P (m - r) q.1 q.2 :=
      (hP.2.2.2.1 r).2 q hq c hc
    have hq' : Q (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * Q (m - r) q.1 q.2 :=
      (hQ.2.2.2.1 r).2 q hq c hc
    change P (m - r) q.1 (c • q.2) + Q (m - r) q.1 (c • q.2) =
      c ^ (m - (r : ℤ)) * (P (m - r) q.1 q.2 + Q (m - r) q.1 q.2)
    rw [hp, hq', mul_add]
  · obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
      fun r q hq => ?_⟩
    change ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖ ≤ _
    calc ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖
        ≤ ‖P (m - r) q.1 q.2‖ + ‖Q (m - r) q.1 q.2‖ := norm_add_le _ _
      _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
          add_le_add (hG1 r q hq) (hG2 r q hq)
      _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
      _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private theorem g5d_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq s hs => ?_⟩
    have hp : P (m - r) q.1 (s • q.2) = s ^ (m - (r : ℤ)) * P (m - r) q.1 q.2 :=
      (hP.2.2.2.1 r).2 q hq s hs
    change c * P (m - r) q.1 (s • q.2) = s ^ (m - (r : ℤ)) * (c * P (m - r) q.1 q.2)
    rw [hp]; ring
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r q hq => ?_⟩
    have hGr : ‖P (m - r) q.1 q.2‖ ≤ M * A ^ r * (r.factorial : ℝ) := hG r q hq
    change ‖c * P (m - r) q.1 q.2‖ ≤ _
    calc ‖c * P (m - r) q.1 q.2‖
        = ‖c‖ * ‖P (m - r) q.1 q.2‖ := norm_mul _ _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left hGr (norm_nonneg _)
      _ = (‖c‖ * M) * A ^ r * (r.factorial : ℝ) := by ring

private theorem g5d_f1ZIsAnalytic_sub_one_neg1 {U : Set F1PhasePt} {T : F1ZSym}
    (hT : f1ZIsAnalytic 0 U T) (hF : f1FirstUnitClass U T) :
    f1ZIsAnalytic (-1) U (f1ZSub T f1ZOne) := by
  have h1 := g5d_f1ZIsAnalytic_one hT.2.1 hT.2.2.1
  have hsub0 : f1ZIsAnalytic 0 U (f1ZSub T f1ZOne) :=
    g5d_f1ZIsAnalytic_of_eqOn (g5d_f1ZIsAnalytic_add hT (g5d_f1ZIsAnalytic_smul (-1) h1))
      (fun d q _ => by simp [f1ZAdd, f1ZSmul, f1ZSub]; ring)
  refine ⟨fun d hd q hq => ?_, hT.2.1, hT.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0; simp [f1ZSub, f1ZOne, f1OfDrop, f1DropOne, hF.2 q hq]
    · have hgt : (0 : ℤ) < d := by omega
      simp [f1ZSub, hT.1 d hgt q hq, h1.1 d hgt q hq]
  · have hEq : f1Piece (f1ToDrop (-1) (f1ZSub T f1ZOne)) r =
        f1Piece (f1ToDrop 0 (f1ZSub T f1ZOne)) (r + 1) := by
      funext q; simp only [f1Piece, f1ToDrop]; congr 1; omega
    have hdeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [hEq, hdeg]; exact hsub0.2.2.2.1 (r + 1)
  · obtain ⟨M, A, hM, hA, hG⟩ := hsub0.2.2.2.2 K hK hKU
    refine ⟨M * A, 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
    have hdeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    change ‖f1ZSub T f1ZOne ((-1 : ℤ) - (r : ℤ)) q.1 q.2‖ ≤ _
    rw [hdeg]
    calc ‖f1ZSub T f1ZOne ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) q.1 q.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := hG (r + 1) q hq
      _ = (M * A) * A ^ r * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (M * A) * A ^ r * ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by
          have hr : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
            induction k with
            | zero => norm_num
            | succ n ih =>
              push_cast at ih ⊢
              rw [pow_succ]
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
              linarith
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hr r) (Nat.cast_nonneg _)) (by positivity)
      _ = (M * A) * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow]; ring

private theorem g5d_extend_analytic_op (U : Set F1PhasePt) (hOU : IsOpen U) (hCU : f1IsConic U)
    (Qt : ℤ → F1ZSym → F1ZSym)
    (hloc : ∀ m P P', f1ZIsAnalytic m U P → f1ZIsAnalytic m U P' → f1ZEqOn U P P' →
      f1ZEqOn U (Qt m P) (Qt m P'))
    (hfilt : ∀ m m' P, m ≤ m' → f1ZIsAnalytic m U P → f1ZEqOn U (Qt m' P) (Qt m P))
    (hlin : ∀ m c P1 P2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      f1ZEqOn U (Qt m (f1ZAdd P1 P2)) (f1ZAdd (Qt m P1) (Qt m P2)) ∧
      f1ZEqOn U (Qt m (f1ZSmul c P1)) (f1ZSmul c (Qt m P1))) :
    ∃ k : F1ZSym → F1ZSym,
      (∀ P Q, f1ZEqOn U P Q → f1ZEqOn U (k P) (k Q)) ∧
      (∀ P Q, f1ZEqOn U (k (f1ZAdd P Q)) (f1ZAdd (k P) (k Q))) ∧
      (∀ c P, f1ZEqOn U (k (f1ZSmul c P)) (f1ZSmul c (k P))) ∧
      (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k P) (Qt m P)) := by
  let V := ℤ × U → ℂ
  let res : F1ZSym → V := fun P x => P x.1 x.2.1.1 x.2.1.2
  let S : Submodule ℂ V :=
    { carrier := {v : V | ∃ m : ℤ, ∃ P : F1ZSym, f1ZIsAnalytic m U P ∧ res P = v}
      zero_mem' := ⟨0, f1ZZero, g5d_f1ZIsAnalytic_zero 0 hOU hCU, rfl⟩
      add_mem' := by
        rintro v1 v2 ⟨m1, P1, hP1, rfl⟩ ⟨m2, P2, hP2, rfl⟩
        exact ⟨max m1 m2, f1ZAdd P1 P2,
          g5d_f1ZIsAnalytic_add (g5d_f1ZIsAnalytic_shift (le_max_left m1 m2) hP1)
            (g5d_f1ZIsAnalytic_shift (le_max_right m1 m2) hP2), rfl⟩
      smul_mem' := by
        rintro c v ⟨m, P, hP, rfl⟩; exact ⟨m, f1ZSmul c P, g5d_f1ZIsAnalytic_smul c hP, rfl⟩ }
  have hwd : ∀ (v : S) (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P → res P = v.1 →
      ∀ x : ℤ × U,
        Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2 =
        Qt m P x.1 x.2.1.1 x.2.1.2 := fun v m P hP hres x => by
    set m0 := Classical.choose v.2
    set P0 := Classical.choose (Classical.choose_spec v.2)
    have hspec := Classical.choose_spec (Classical.choose_spec v.2)
    have hEq : f1ZEqOn U P0 P := fun d q hq => congrFun (hspec.2.trans hres.symm) (d, ⟨q, hq⟩)
    set M := max m0 m
    exact (hfilt m0 M P0 (le_max_left m0 m) hspec.1 x.1 x.2.1 x.2.2).symm.trans
      ((hloc M P0 P (g5d_f1ZIsAnalytic_shift (le_max_left m0 m) hspec.1)
        (g5d_f1ZIsAnalytic_shift (le_max_right m0 m) hP) hEq x.1 x.2.1 x.2.2).trans
        (hfilt m M P (le_max_right m0 m) hP x.1 x.2.1 x.2.2))
  classical
  let T0 : S →ₗ[ℂ] V :=
    { toFun := fun v x =>
        Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
      map_add' := fun v1 v2 => by
        obtain ⟨m1, P1, hP1, hr1⟩ := v1.2; obtain ⟨m2, P2, hP2, hr2⟩ := v2.2
        set M := max m1 m2
        have hP1M := g5d_f1ZIsAnalytic_shift (le_max_left m1 m2) hP1
        have hP2M := g5d_f1ZIsAnalytic_shift (le_max_right m1 m2) hP2
        funext x
        have hadd_res : res (f1ZAdd P1 P2) = (v1 + v2).1 := by
          funext y; change P1 y.1 y.2.1.1 y.2.1.2 + P2 y.1 y.2.1.1 y.2.1.2 = v1.1 y + v2.1 y
          rw [← congrFun hr1 y, ← congrFun hr2 y]
        rw [hwd (v1 + v2) M (f1ZAdd P1 P2) (g5d_f1ZIsAnalytic_add hP1M hP2M) hadd_res x,
          (hlin M 1 P1 P2 hP1M hP2M).1 x.1 x.2.1 x.2.2]
        change Qt M P1 x.1 x.2.1.1 x.2.1.2 + Qt M P2 x.1 x.2.1.1 x.2.1.2 =
          Qt (Classical.choose v1.2) (Classical.choose (Classical.choose_spec v1.2)) x.1 x.2.1.1 x.2.1.2 +
          Qt (Classical.choose v2.2) (Classical.choose (Classical.choose_spec v2.2)) x.1 x.2.1.1 x.2.1.2
        rw [hwd v1 M P1 hP1M hr1 x, hwd v2 M P2 hP2M hr2 x]
      map_smul' := fun c v => by
        obtain ⟨m, P, hP, hr⟩ := v.2; funext x
        have hsmul_res : res (f1ZSmul c P) = (c • v).1 := by
          funext y; change c * P y.1 y.2.1.1 y.2.1.2 = c * v.1 y
          rw [← congrFun hr y]
        rw [hwd (c • v) m (f1ZSmul c P) (g5d_f1ZIsAnalytic_smul c hP) hsmul_res x,
          (hlin m c P P hP hP).2 x.1 x.2.1 x.2.2]
        simp only [RingHom.id_apply]
        change c * Qt m P x.1 x.2.1.1 x.2.1.2 =
          c * Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
        rw [hwd v m P hP hr x] }
  obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
  let T : V →ₗ[ℂ] V := T0.comp (Submodule.projectionOnto S Rcomp hRcomp)
  let k : F1ZSym → F1ZSym := fun P d y p =>
    if h : (y, p) ∈ U then T (res P) (d, ⟨(y, p), h⟩) else 0
  refine ⟨k,
    fun P Q hPQ d q hq => by
      have hres : res P = res Q := by funext x; exact hPQ x.1 x.2.1 x.2.2
      simp only [k, hq, ↓reduceDIte, hres],
    fun P Q d q hq => by
      have hres : res (f1ZAdd P Q) = res P + res Q := rfl
      simp only [k, hq, ↓reduceDIte, hres, map_add, f1ZAdd]; rfl,
    fun c P d q hq => by
      have hres : res (f1ZSmul c P) = c • res P := rfl
      simp only [k, hq, ↓reduceDIte, hres, map_smul, f1ZSmul]; rfl,
    fun m P hP d q hq => by
      have hmem : res P ∈ S := ⟨m, P, hP, rfl⟩
      simp only [k, hq, ↓reduceDIte, T, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_left hRcomp ⟨res P, hmem⟩]
      exact hwd ⟨res P, hmem⟩ m P hP rfl (d, ⟨q, hq⟩)⟩

private theorem g5d_atlasSame_symm {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × (Fin 5 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem g5d_atlasSame_trans {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × (Fin 5 → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have hc := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (by rw [hpq.2]; exact hqr.1)
  exact ⟨hc.1, by rw [← hc.2, hpq.2, hqr.2]⟩

private theorem g5d_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord φ p i = atlasCoord φ q i := by
  have hc := hA.2.2.2.2.2.2.1 p.1 q.1 i p.2 hpq.1 (by rw [hpq.2]; exact hq)
  exact ⟨hc.1, by change φ p.1 i p.2 = φ q.1 i q.2; rw [← hc.2, hpq.2]⟩

private theorem g5d_atlasMapsTo_of_mem {ι κ : Type}
    {U1 : ι → Set (Fin 5 → ℂ)} {O1 : ι → ι → Set (Fin 5 → ℂ)}
    {φ1 : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {U2 : κ → Set (Fin 5 → ℂ)} {O2 : κ → κ → Set (Fin 5 → ℂ)}
    {φ2 : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (_hA1 : IsHoloAtlas 5 U1 O1 φ1) (hA2 : IsHoloAtlas 5 U2 O2 φ2)
    (hf : IsAtlasMapOn O1 φ1 O2 φ2 V f)
    {p : ι × (Fin 5 → ℂ)} {q : κ × (Fin 5 → ℂ)}
    (hpV : p.2 ∈ V p.1) (hMap : AtlasMapsTo O1 φ1 O2 φ2 V f p q) :
    AtlasSame O2 φ2 (f p) q := by
  obtain ⟨p0, hpp0, hp0V, hfp0q⟩ := hMap
  exact g5d_atlasSame_trans hA2 (hf.1 p p0 hpV hp0V hpp0) hfp0q

private theorem g5d_g1Act_deg0_zero (P : F1ZSym) (f : G1ModForm) (q : G1Q) (t : ℂ) :
    g1Act 0 P f 0 q t = P 0 ![0, q 0, q 1] ![1, 0, 0] * f 0 q t := by
  simp [g1Act, g1SymTaylorCoeff, g1ModIterQ, g1ModPiece, f1ZPiece]

private theorem g5d_dirD_congr {U : Set F1PhasePt} (hOU : IsOpen U) (v : F1PhasePt)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    fderiv ℂ f q v = fderiv ℂ g q v :=
  congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hq) hfg))

private theorem g5d_dirD_iter_congr {U : Set F1PhasePt} (hOU : IsOpen U) (v : F1PhasePt) (n : ℕ)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] f) ((fun h z => fderiv ℂ h z v)^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact g5d_dirD_congr hOU v ih hq

private theorem g5d_dirD_iter_analyticOnNhd {U : Set F1PhasePt} (v : F1PhasePt) (n : ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ']
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih q hq).fderiv

private theorem g5d_f1IterY_add {U : Set F1PhasePt} (hOU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α (fun z => f z + g z)) (fun z => f1IterY α f z + f1IterY α g z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 g1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U → AnalyticOnNhd ℂ g1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => f1 z + g1 z))
        (fun z => (fun h z => fderiv ℂ h z v)^[n] f1 z + (fun h z => fderiv ℂ h z v)^[n] g1 z) U := by
    intro v n; induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro f1 g1 hf1 hg1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5d_dirD_congr hOU v (ih hf1 hg1) hq,
        fderiv_fun_add ((g5d_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)
          ((g5d_dirD_iter_analyticOnNhd v n hg1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (Pi.single 0 1, 0) (α 0) hf hg
  have h0f := g5d_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hf
  have h0g := g5d_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hg
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1]
      ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] (fun z => f z + g z)))
      (fun z => (fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1] ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] f) z +
        (fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1] ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] g) z) U :=
    fun q hq => (g5d_dirD_iter_congr hOU (Pi.single 1 1, 0) (α 1) h0 hq).trans
      (hstep (Pi.single 1 1, 0) (α 1) h0f h0g hq)
  have h1f := g5d_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0f
  have h1g := g5d_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0g
  exact fun q hq => (g5d_dirD_iter_congr hOU (Pi.single 2 1, 0) (α 2) h1 hq).trans
    (hstep (Pi.single 2 1, 0) (α 2) h1f h1g hq)

private theorem g5d_f1IterP_add {U : Set F1PhasePt} (hOU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterP α (fun z => f z + g z)) (fun z => f1IterP α f z + f1IterP α g z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 g1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U → AnalyticOnNhd ℂ g1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => f1 z + g1 z))
        (fun z => (fun h z => fderiv ℂ h z v)^[n] f1 z + (fun h z => fderiv ℂ h z v)^[n] g1 z) U := by
    intro v n; induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro f1 g1 hf1 hg1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5d_dirD_congr hOU v (ih hf1 hg1) hq,
        fderiv_fun_add ((g5d_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)
          ((g5d_dirD_iter_analyticOnNhd v n hg1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (0, Pi.single 0 1) (α 0) hf hg
  have h0f := g5d_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hf
  have h0g := g5d_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hg
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1]
      ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] (fun z => f z + g z)))
      (fun z => (fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1] ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] f) z +
        (fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1] ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] g) z) U :=
    fun q hq => (g5d_dirD_iter_congr hOU (0, Pi.single 1 1) (α 1) h0 hq).trans
      (hstep (0, Pi.single 1 1) (α 1) h0f h0g hq)
  have h1f := g5d_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1) h0f
  have h1g := g5d_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1) h0g
  exact fun q hq => (g5d_dirD_iter_congr hOU (0, Pi.single 2 1) (α 2) h1 hq).trans
    (hstep (0, Pi.single 2 1) (α 2) h1f h1g hq)

private theorem g5d_f1IterY_smul {U : Set F1PhasePt} (hOU : IsOpen U) (c : ℂ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α (fun z => c * f z)) (fun z => c * f1IterY α f z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => c * f1 z))
        (fun z => c * (fun h z => fderiv ℂ h z v)^[n] f1 z) U := by
    intro v n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro f1 hf1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5d_dirD_congr hOU v (ih hf1) hq,
        fderiv_const_mul ((g5d_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (Pi.single 0 1, 0) (α 0) hf
  have h0f := g5d_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hf
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1]
      ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] (fun z => c * f z)))
      (fun z => c * (fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1]
        ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] f) z) U :=
    fun q hq => (g5d_dirD_iter_congr hOU (Pi.single 1 1, 0) (α 1) h0 hq).trans
      (hstep (Pi.single 1 1, 0) (α 1) h0f hq)
  have h1f := g5d_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0f
  exact fun q hq => (g5d_dirD_iter_congr hOU (Pi.single 2 1, 0) (α 2) h1 hq).trans
    (hstep (Pi.single 2 1, 0) (α 2) h1f hq)

private theorem g5d_f1IterP_smul {U : Set F1PhasePt} (hOU : IsOpen U) (c : ℂ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterP α (fun z => c * f z)) (fun z => c * f1IterP α f z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => c * f1 z))
        (fun z => c * (fun h z => fderiv ℂ h z v)^[n] f1 z) U := by
    intro v n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro f1 hf1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5d_dirD_congr hOU v (ih hf1) hq,
        fderiv_const_mul ((g5d_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (0, Pi.single 0 1) (α 0) hf
  have h0f := g5d_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hf
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1]
      ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] (fun z => c * f z)))
      (fun z => c * (fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1]
        ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] f) z) U :=
    fun q hq => (g5d_dirD_iter_congr hOU (0, Pi.single 1 1) (α 1) h0 hq).trans
      (hstep (0, Pi.single 1 1) (α 1) h0f hq)
  have h1f := g5d_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1) h0f
  exact fun q hq => (g5d_dirD_iter_congr hOU (0, Pi.single 2 1) (α 2) h1 hq).trans
    (hstep (0, Pi.single 2 1) (α 2) h1f hq)

/-! ### Part 2b: Ruling-Swap Automorphism (`g5dSwapSym`) and Antilinear Module Semilinearity (`g5d_modFormConj_g1Act`) -/

private def g5dSwapPhase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1])

private def g5dSwapSym (P : F1ZSym) : F1ZSym :=
  fun d y p => P d ![y 0, y 2, y 1] ![p 0, p 2, p 1]

private def g5dConjModPt (qt : G1ModPt) : G1ModPt :=
  (![star (qt.1 1), star (qt.1 0)], star qt.2)

private theorem g5d_swapPhase_invol (q : F1PhasePt) : g5dSwapPhase (g5dSwapPhase q) = q := by
  apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private theorem g5d_swapPhase_norm (q : F1PhasePt) : ‖g5dSwapPhase q‖ = ‖q‖ := by
  have hvec : ∀ v : F1Coord, ‖(![v 0, v 2, v 1] : F1Coord)‖ = ‖v‖ := fun v => by
    have hle : ∀ w : F1Coord, ‖(![w 0, w 2, w 1] : F1Coord)‖ ≤ ‖w‖ := fun w => by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
      intro i; fin_cases i
      · exact norm_le_pi_norm w 0
      · exact norm_le_pi_norm w 2
      · exact norm_le_pi_norm w 1
    refine le_antisymm (hle v) ?_
    have h2 := hle ![v 0, v 2, v 1]
    have heq : (![(![v 0, v 2, v 1] : F1Coord) 0, (![v 0, v 2, v 1] : F1Coord) 2,
        (![v 0, v 2, v 1] : F1Coord) 1] : F1Coord) = v := by funext i; fin_cases i <;> rfl
    rwa [heq] at h2
  simp only [g5dSwapPhase, Prod.norm_def, hvec]

private def g5dSwapCLM : F1PhasePt →L[ℂ] F1PhasePt :=
  LinearMap.mkContinuous
    { toFun := g5dSwapPhase
      map_add' := fun a b => by
        apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
      map_smul' := fun c a => by
        apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase]) }
    1 (fun q => by rw [one_mul]; exact (g5d_swapPhase_norm q).le)

private theorem g5d_dirD_comm {U : Set F1PhasePt} (hOU : IsOpen U) (v w : F1PhasePt)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    fderiv ℂ (fun z => fderiv ℂ f z w) q v = fderiv ℂ (fun z => fderiv ℂ f z v) q w := by
  have _ := hOU
  have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f q := (hf q hq).contDiffAt
  have h1 : fderiv ℂ (fun z => fderiv ℂ f z w) q v = (fderiv ℂ (fderiv ℂ f) q v) w := by
    have hd : HasFDerivAt (fun z => (ContinuousLinearMap.apply ℂ ℂ w) (fderiv ℂ f z))
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ f) q)) q :=
      (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp q ((hf q hq).fderiv.differentiableAt.hasFDerivAt)
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hd.fderiv
  have h2 : fderiv ℂ (fun z => fderiv ℂ f z v) q w = (fderiv ℂ (fderiv ℂ f) q w) v := by
    have hd : HasFDerivAt (fun z => (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ f z))
        ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ f) q)) q :=
      (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp q ((hf q hq).fderiv.differentiableAt.hasFDerivAt)
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L w) hd.fderiv
  rw [h1, h2]
  exact (hcd.isSymmSndFDerivAt le_top).eq v w

private theorem g5d_dirD_iter_comm {U : Set F1PhasePt} (hOU : IsOpen U) (v w : F1PhasePt) (k l : ℕ) :
    ∀ {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] ((fun h z => fderiv ℂ h z w)^[l] f))
        ((fun h z => fderiv ℂ h z w)^[l] ((fun h z => fderiv ℂ h z v)^[k] f)) U := by
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ihk =>
    have hstep1 : ∀ (n : ℕ) {g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g U →
        Set.EqOn (fun z => fderiv ℂ ((fun h x => fderiv ℂ h x w)^[n] g) z v)
          ((fun h x => fderiv ℂ h x w)^[n] (fun z => fderiv ℂ g z v)) U := by
      intro n
      induction n with
      | zero => intro _ _ _ _; rfl
      | succ n ihn =>
        intro g hg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hgn : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x w)^[n] g) U := g5d_dirD_iter_analyticOnNhd w n hg
        have hc := g5d_dirD_comm hOU v w hgn hq
        have heq := g5d_dirD_congr hOU w (ihn hg) hq
        exact hc.trans heq
    intro f hf q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := g5d_dirD_congr hOU v (ihk hf) hq
    have hfk : AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] f) U := g5d_dirD_iter_analyticOnNhd v k hf
    exact h1.trans (hstep1 l hfk hq)

private theorem g5d_swap_dirD_iter {U : Set F1PhasePt} (hOU : IsOpen U)
    (hUswap : ∀ q ∈ U, g5dSwapPhase q ∈ U) (v : F1PhasePt) (k : ℕ) :
    ∀ {f : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => f (g5dSwapPhase z)))
        (fun z => ((fun h x => fderiv ℂ h x (g5dSwapPhase v))^[k] f) (g5dSwapPhase z)) U := by
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro f hf q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := g5d_dirD_congr hOU v (ih hf) hq
    have hfk := g5d_dirD_iter_analyticOnNhd (g5dSwapPhase v) k hf (g5dSwapPhase q) (hUswap q hq)
    have hcomp : HasFDerivAt (fun z => ((fun h x => fderiv ℂ h x (g5dSwapPhase v))^[k] f) (g5dSwapCLM z))
        ((fderiv ℂ ((fun h x => fderiv ℂ h x (g5dSwapPhase v))^[k] f) (g5dSwapPhase q)).comp g5dSwapCLM) q :=
      hfk.differentiableAt.hasFDerivAt.comp q g5dSwapCLM.hasFDerivAt
    have h2 : fderiv ℂ (fun z => ((fun h x => fderiv ℂ h x (g5dSwapPhase v))^[k] f) (g5dSwapPhase z)) q v =
        fderiv ℂ ((fun h x => fderiv ℂ h x (g5dSwapPhase v))^[k] f) (g5dSwapPhase q) (g5dSwapPhase v) :=
      congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv
    exact h1.trans h2

private theorem g5d_swap_f1IterP {U : Set F1PhasePt} (hOU : IsOpen U)
    (hUswap : ∀ q ∈ U, g5dSwapPhase q ∈ U) (a0 a1 a2 : ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterP ![a0, a1, a2] (fun z => f (g5dSwapPhase z)) q =
      f1IterP ![a0, a2, a1] f (g5dSwapPhase q) := by
  have hv0 : g5dSwapPhase (0, Pi.single 0 1) = (0, Pi.single 0 1) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
  have hv1 : g5dSwapPhase (0, Pi.single 1 1) = (0, Pi.single 2 1) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
  have hv2 : g5dSwapPhase (0, Pi.single 2 1) = (0, Pi.single 1 1) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
  have h0 : Set.EqOn ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[a0] (fun z => f (g5dSwapPhase z)))
      (fun z => ((fun h x => fderiv ℂ h x (0, Pi.single 0 1))^[a0] f) (g5dSwapPhase z)) U := by
    simpa [hv0] using g5d_swap_dirD_iter hOU hUswap (0, Pi.single 0 1) a0 hf
  have hf0 : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x (0, Pi.single 0 1))^[a0] f) U :=
    g5d_dirD_iter_analyticOnNhd _ a0 hf
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[a1]
        ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[a0] (fun z => f (g5dSwapPhase z))))
      (fun z => ((fun h x => fderiv ℂ h x (0, Pi.single 2 1))^[a1]
        ((fun h x => fderiv ℂ h x (0, Pi.single 0 1))^[a0] f)) (g5dSwapPhase z)) U := fun z hz => by
    have ha := g5d_dirD_iter_congr hOU (0, Pi.single 1 1) a1 h0 hz
    have hb := g5d_swap_dirD_iter hOU hUswap (0, Pi.single 1 1) a1 hf0 hz
    rw [hv1] at hb; exact ha.trans hb
  have hf1 : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x (0, Pi.single 2 1))^[a1]
      ((fun h x => fderiv ℂ h x (0, Pi.single 0 1))^[a0] f)) U :=
    g5d_dirD_iter_analyticOnNhd _ a1 hf0
  have h2a := g5d_dirD_iter_congr hOU (0, Pi.single 2 1) a2 h1 hq
  have h2b := g5d_swap_dirD_iter hOU hUswap (0, Pi.single 2 1) a2 hf1 hq
  rw [hv2] at h2b
  have hcomm := g5d_dirD_iter_comm hOU (0, Pi.single 1 1) (0, Pi.single 2 1) a2 a1 hf0 (hUswap q hq)
  unfold f1IterP f1DP
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact h2a.trans (h2b.trans hcomm)

private theorem g5d_swap_f1IterY {U : Set F1PhasePt} (hOU : IsOpen U)
    (hUswap : ∀ q ∈ U, g5dSwapPhase q ∈ U) (a0 a1 a2 : ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterY ![a0, a1, a2] (fun z => f (g5dSwapPhase z)) q =
      f1IterY ![a0, a2, a1] f (g5dSwapPhase q) := by
  have hv0 : g5dSwapPhase (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
  have hv1 : g5dSwapPhase (Pi.single 1 1, 0) = (Pi.single 2 1, 0) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
  have hv2 : g5dSwapPhase (Pi.single 2 1, 0) = (Pi.single 1 1, 0) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
  have h0 : Set.EqOn ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[a0] (fun z => f (g5dSwapPhase z)))
      (fun z => ((fun h x => fderiv ℂ h x (Pi.single 0 1, 0))^[a0] f) (g5dSwapPhase z)) U := by
    simpa [hv0] using g5d_swap_dirD_iter hOU hUswap (Pi.single 0 1, 0) a0 hf
  have hf0 : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x (Pi.single 0 1, 0))^[a0] f) U :=
    g5d_dirD_iter_analyticOnNhd _ a0 hf
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[a1]
        ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[a0] (fun z => f (g5dSwapPhase z))))
      (fun z => ((fun h x => fderiv ℂ h x (Pi.single 2 1, 0))^[a1]
        ((fun h x => fderiv ℂ h x (Pi.single 0 1, 0))^[a0] f)) (g5dSwapPhase z)) U := fun z hz => by
    have ha := g5d_dirD_iter_congr hOU (Pi.single 1 1, 0) a1 h0 hz
    have hb := g5d_swap_dirD_iter hOU hUswap (Pi.single 1 1, 0) a1 hf0 hz
    rw [hv1] at hb; exact ha.trans hb
  have hf1 : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x (Pi.single 2 1, 0))^[a1]
      ((fun h x => fderiv ℂ h x (Pi.single 0 1, 0))^[a0] f)) U :=
    g5d_dirD_iter_analyticOnNhd _ a1 hf0
  have h2a := g5d_dirD_iter_congr hOU (Pi.single 2 1, 0) a2 h1 hq
  have h2b := g5d_swap_dirD_iter hOU hUswap (Pi.single 2 1, 0) a2 hf1 hq
  rw [hv2] at h2b
  have hcomm := g5d_dirD_iter_comm hOU (Pi.single 1 1, 0) (Pi.single 2 1, 0) a2 a1 hf0 (hUswap q hq)
  unfold f1IterY f1DY
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact h2a.trans (h2b.trans hcomm)

private theorem g5d_swapSym_analytic {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hUswap : ∀ q ∈ U, g5dSwapPhase q ∈ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (g5dSwapSym P) := by
  refine ⟨fun d hd q hq => hP.1 d hd (g5dSwapPhase q) (hUswap q hq), hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    exact ((hP.2.2.2.1 r).1 (g5dSwapPhase q) (hUswap q hq)).comp (g5dSwapCLM.analyticAt q)
  · intro q hq c hc
    have hsm : g5dSwapPhase (q.1, c • q.2) = ((g5dSwapPhase q).1, c • (g5dSwapPhase q).2) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
    change f1Piece (f1ToDrop m P) r (g5dSwapPhase (q.1, c • q.2)) = _
    rw [hsm]
    exact (hP.2.2.2.1 r).2 (g5dSwapPhase q) (hUswap q hq) c hc
  · intro K hK hKU
    have hKc : IsCompact (g5dSwapPhase '' K) := hK.image g5dSwapCLM.continuous
    have hKs : g5dSwapPhase '' K ⊆ U := by rintro _ ⟨q, hq, rfl⟩; exact hUswap q (hKU hq)
    obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 _ hKc hKs
    exact ⟨M, A, hM, hA, fun r q hq => hG r (g5dSwapPhase q) ⟨q, hq, rfl⟩⟩

private theorem g5d_swapSym_localOpMap {U : Set F1PhasePt} (hUswap : ∀ q ∈ U, g5dSwapPhase q ∈ U) :
    f1IsLocalOpMap U U g5dSwapSym (fun g q => g (g5dSwapPhase q)) := by
  refine ⟨fun _ _ hPQ d q hq => hPQ d (g5dSwapPhase q) (hUswap q hq),
    fun d q _ => by unfold g5dSwapSym f1ZOne f1OfDrop f1DropOne; split_ifs <;> rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun m P hP => ⟨g5d_swapSym_analytic hUswap hP, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro m n P Q hP hQ d q hq
    have hOU := hP.2.1
    change f1ZProd m n P Q d (g5dSwapPhase q).1 (g5dSwapPhase q).2 =
      f1ZProd m n (g5dSwapSym P) (g5dSwapSym Q) d q.1 q.2
    unfold f1ZProd f1OfDrop
    split_ifs with hd
    · unfold f1DropProd f1MultiSum
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun a0 ha0 => ?_
      set M : ℕ := (m + n - d).toNat - r - s - a0
      have hM : (m + n - d).toNat - r - s + 1 - a0 = M + 1 := by
        have := Finset.mem_range.mp ha0; omega
      rw [hM, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1M : a1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hsub1 : M + 1 - 1 - a1 = M - a1 := by omega
      have hsub2 : (m + n - d).toNat - r - s - a0 - (M - a1) = a1 := by omega
      have hsub3 : (m + n - d).toNat - r - s - a0 - a1 = M - a1 := by omega
      rw [hsub1, hsub2, hsub3]
      have h1 : f1IterP ![a0, a1, M - a1] (f1Piece (f1ToDrop m (g5dSwapSym P)) r) q =
          f1IterP ![a0, M - a1, a1] (f1Piece (f1ToDrop m P) r) (g5dSwapPhase q) :=
        g5d_swap_f1IterP hOU hUswap a0 a1 (M - a1) (hP.2.2.2.1 r).1 hq
      have h2 : f1IterY ![a0, a1, M - a1] (f1Piece (f1ToDrop n (g5dSwapSym Q)) s) q =
          f1IterY ![a0, M - a1, a1] (f1Piece (f1ToDrop n Q) s) (g5dSwapPhase q) :=
        g5d_swap_f1IterY hOU hUswap a0 a1 (M - a1) (hQ.2.2.2.1 s).1 hq
      have hmf : f1MultiFact ![a0, M - a1, a1] = f1MultiFact ![a0, a1, M - a1] := by
        unfold f1MultiFact; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; ring
      change _ * f1IterP ![a0, M - a1, a1] (f1Piece (f1ToDrop m P) r) (g5dSwapPhase q) *
          f1IterY ![a0, M - a1, a1] (f1Piece (f1ToDrop n Q) s) (g5dSwapPhase q) =
        _ * f1IterP ![a0, a1, M - a1] (f1Piece (f1ToDrop m (g5dSwapSym P)) r) q *
          f1IterY ![a0, a1, M - a1] (f1Piece (f1ToDrop n (g5dSwapSym Q)) s) q
      rw [h1, h2, hmf]
    · rfl
  · intro m P hP d q hq
    have hOU := hP.2.1
    change f1ZAdjoint m P d (g5dSwapPhase q).1 (g5dSwapPhase q).2 =
      f1ZAdjoint m (g5dSwapSym P) d q.1 q.2
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint f1MultiSum
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 ha0 => ?_
      set M : ℕ := (m - d).toNat - r - a0
      have hM : (m - d).toNat - r + 1 - a0 = M + 1 := by
        have := Finset.mem_range.mp ha0; omega
      rw [hM, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1M : a1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hsub1 : M + 1 - 1 - a1 = M - a1 := by omega
      have hsub2 : (m - d).toNat - r - a0 - (M - a1) = a1 := by omega
      have hsub3 : (m - d).toNat - r - a0 - a1 = M - a1 := by omega
      rw [hsub1, hsub2, hsub3]
      have hneg_ana : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U := fun z hz => by
        have hz' : (z.1, -z.2) ∈ U := by simpa [neg_one_smul] using hP.2.2.1 z hz (-1) (by norm_num)
        exact ((hP.2.2.2.1 r).1 (z.1, -z.2) hz').comp
          (f := fun w : F1PhasePt => (w.1, -w.2)) (analyticAt_fst.prod analyticAt_snd.neg)
      have hneg_sw : f1NegMom (f1Piece (f1ToDrop m (g5dSwapSym P)) r) =
          fun z => f1NegMom (f1Piece (f1ToDrop m P) r) (g5dSwapPhase z) := by
        funext z; unfold f1NegMom f1Piece f1ToDrop g5dSwapSym g5dSwapPhase
        congr 1; funext i; fin_cases i <;> simp
      have hY_eq : Set.EqOn (f1IterY ![a0, a1, M - a1] (f1NegMom (f1Piece (f1ToDrop m (g5dSwapSym P)) r)))
          (fun z => f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r)) (g5dSwapPhase z)) U := by
        intro z hz; rw [hneg_sw]; exact g5d_swap_f1IterY hOU hUswap a0 a1 (M - a1) hneg_ana hz
      have hY_ana : AnalyticOnNhd ℂ (f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r))) U :=
        g5d_dirD_iter_analyticOnNhd _ _ (g5d_dirD_iter_analyticOnNhd _ _ (g5d_dirD_iter_analyticOnNhd _ _ hneg_ana))
      have hP1 : f1IterP ![a0, a1, M - a1]
            (f1IterY ![a0, a1, M - a1] (f1NegMom (f1Piece (f1ToDrop m (g5dSwapSym P)) r))) q =
          f1IterP ![a0, a1, M - a1]
            (fun z => f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r)) (g5dSwapPhase z)) q := by
        unfold f1IterP f1DP
        exact g5d_dirD_iter_congr hOU (0, Pi.single 2 1) _
          (g5d_dirD_iter_congr hOU (0, Pi.single 1 1) _
            (g5d_dirD_iter_congr hOU (0, Pi.single 0 1) _ hY_eq)) hq
      have hP2 := g5d_swap_f1IterP hOU hUswap a0 a1 (M - a1) hY_ana hq
      have hmf : f1MultiFact ![a0, M - a1, a1] = f1MultiFact ![a0, a1, M - a1] := by
        unfold f1MultiFact; simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; ring
      change _ * f1IterP ![a0, M - a1, a1] (f1IterY ![a0, M - a1, a1] (f1NegMom (f1Piece (f1ToDrop m P) r))) (g5dSwapPhase q) =
        _ * f1IterP ![a0, a1, M - a1] (f1IterY ![a0, a1, M - a1] (f1NegMom (f1Piece (f1ToDrop m (g5dSwapSym P)) r))) q
      rw [hP1, hP2, hmf]
    · rfl

private theorem g5d_conjModPt_invol (qt : G1ModPt) : g5dConjModPt (g5dConjModPt qt) = qt := by
  apply Prod.ext
  · funext i; fin_cases i <;> simp [g5dConjModPt]
  · simp [g5dConjModPt]

private theorem g5d_conjModPt_add (a b : G1ModPt) :
    g5dConjModPt (a + b) = g5dConjModPt a + g5dConjModPt b := by
  apply Prod.ext
  · funext i; fin_cases i <;> simp [g5dConjModPt]
  · simp [g5dConjModPt]

private theorem g5d_conjModPt_smul (c : ℂ) (a : G1ModPt) :
    g5dConjModPt (c • a) = star c • g5dConjModPt a := by
  apply Prod.ext
  · funext i; fin_cases i <;> simp [g5dConjModPt]
  · simp [g5dConjModPt]

private theorem g5d_conjModPt_norm (qt : G1ModPt) : ‖g5dConjModPt qt‖ = ‖qt‖ := by
  have hq : ‖(![star (qt.1 1), star (qt.1 0)] : G1Q)‖ = ‖qt.1‖ := by
    have hle : ∀ w : G1Q, ‖(![star (w 1), star (w 0)] : G1Q)‖ ≤ ‖w‖ := fun w => by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
      intro i; fin_cases i
      · simpa [norm_star] using norm_le_pi_norm w 1
      · simpa [norm_star] using norm_le_pi_norm w 0
    refine le_antisymm (hle qt.1) ?_
    have h2 := hle ![star (qt.1 1), star (qt.1 0)]
    have heq : (![star ((![star (qt.1 1), star (qt.1 0)] : G1Q) 1),
        star ((![star (qt.1 1), star (qt.1 0)] : G1Q) 0)] : G1Q) = qt.1 := by
      funext i; fin_cases i <;> simp
    rwa [heq] at h2
  simp only [g5dConjModPt, Prod.norm_def, hq, norm_star]

private theorem g5d_conjModPt_analyticAt {f : G1ModPt → ℂ} {qt0 : G1ModPt}
    (hf : AnalyticAt ℂ f (g5dConjModPt qt0)) :
    AnalyticAt ℂ (fun qt => star (f (g5dConjModPt qt))) qt0 := by
  obtain ⟨p, r, hp⟩ := hf
  let pConj : FormalMultilinearSeries ℂ G1ModPt ℂ := fun n =>
    MultilinearMap.mkContinuous
      { toFun := fun v => star (p n (fun i => g5dConjModPt (v i)))
        map_update_add' := fun v i x y => by
          classical
          have hupd : (fun j => g5dConjModPt (Function.update v i (x + y) j)) =
              Function.update (fun j => g5dConjModPt (v j)) i (g5dConjModPt x + g5dConjModPt y) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [g5d_conjModPt_add]
            · simp [hj]
          have hu1 : (fun j => g5dConjModPt (Function.update v i x j)) =
              Function.update (fun j => g5dConjModPt (v j)) i (g5dConjModPt x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          have hu2 : (fun j => g5dConjModPt (Function.update v i y j)) =
              Function.update (fun j => g5dConjModPt (v j)) i (g5dConjModPt y) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hu1, hu2, (p n).map_update_add, star_add]
        map_update_smul' := fun v i c x => by
          classical
          have hupd : (fun j => g5dConjModPt (Function.update v i (c • x) j)) =
              Function.update (fun j => g5dConjModPt (v j)) i (star c • g5dConjModPt x) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [g5d_conjModPt_smul]
            · simp [hj]
          have hu1 : (fun j => g5dConjModPt (Function.update v i x j)) =
              Function.update (fun j => g5dConjModPt (v j)) i (g5dConjModPt x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hu1, (p n).map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
      ‖p n‖
      (fun v => by
        change ‖star (p n (fun i => g5dConjModPt (v i)))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
        rw [norm_star]
        calc ‖p n (fun i => g5dConjModPt (v i))‖
            ≤ ‖p n‖ * ∏ i, ‖g5dConjModPt (v i)‖ := (p n).le_opNorm _
          _ = ‖p n‖ * ∏ i, ‖v i‖ := by simp_rw [g5d_conjModPt_norm])
  have hnorm_le : ∀ n, ‖pConj n‖ ≤ ‖p n‖ := fun n =>
    MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p n)) _
  have hrad : p.radius ≤ pConj.radius := by
    rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]
    refine iSup_le fun r' => iSup_le fun C => iSup_le fun hC => ?_
    refine le_iSup_of_le r' (le_iSup_of_le C (le_iSup_of_le ?_ le_rfl))
    intro n; exact (mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r'.coe_nonneg n)).trans (hC n)
  refine ⟨pConj, r, hp.r_le.trans hrad, hp.r_pos, fun {y} hy => ?_⟩
  have hy' : g5dConjModPt y ∈ Metric.eball (0 : G1ModPt) r := by
    rw [Metric.mem_eball, edist_zero_right] at hy ⊢
    have hnn : ‖g5dConjModPt y‖₊ = ‖y‖₊ := NNReal.coe_inj.mp (g5d_conjModPt_norm y)
    simpa [enorm_eq_nnnorm, hnn] using hy
  have hsum := HasSum.map (hp.hasSum hy') (starAddEquiv : ℂ ≃+ ℂ) continuous_star
  have hEq : ((starAddEquiv : ℂ ≃+ ℂ) ∘ fun n => p n (fun _ => g5dConjModPt y)) =
      fun n => pConj n (fun _ => y) := funext fun _ => rfl
  rw [hEq, ← g5d_conjModPt_add] at hsum
  exact hsum

private theorem g5d_conjModPt_fderiv {f : G1ModPt → ℂ} {qt : G1ModPt}
    (hf : DifferentiableAt ℂ f (g5dConjModPt qt)) (v : G1ModPt) :
    fderiv ℂ (fun x => star (f (g5dConjModPt x))) qt v =
      star (fderiv ℂ f (g5dConjModPt qt) (g5dConjModPt v)) := by
  let L := fderiv ℂ f (g5dConjModPt qt)
  have hL : HasFDerivAt f L (g5dConjModPt qt) := hf.hasFDerivAt
  let Lc : G1ModPt →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun w => star (L (g5dConjModPt w))
        map_add' := fun w1 w2 => by rw [g5d_conjModPt_add, map_add, star_add]
        map_smul' := fun c w => by rw [g5d_conjModPt_smul, map_smul]; simp }
      ‖L‖ (fun w => by
        change ‖star (L (g5dConjModPt w))‖ ≤ ‖L‖ * ‖w‖
        rw [norm_star, ← g5d_conjModPt_norm w]; exact L.le_opNorm _)
  have hLc : HasFDerivAt (fun x => star (f (g5dConjModPt x))) Lc qt := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
    rw [Asymptotics.isLittleO_iff] at hL ⊢
    intro c hc
    have hev := hL hc
    have hcont : Continuous g5dConjModPt := by
      have h1 : Continuous (fun qt : G1ModPt => (![star (qt.1 1), star (qt.1 0)] : G1Q)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
          · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)
      exact h1.prodMk (continuous_star.comp continuous_snd)
    have htend : Filter.Tendsto g5dConjModPt (𝓝 0) (𝓝 0) := by
      have h0 : g5dConjModPt 0 = 0 := by apply Prod.ext <;> (try funext i; fin_cases i) <;> simp [g5dConjModPt]
      have hc0 := hcont.continuousAt (x := (0 : G1ModPt))
      rwa [ContinuousAt, h0] at hc0
    filter_upwards [htend.eventually hev] with h hh
    have hEq : star (f (g5dConjModPt (qt + h))) - star (f (g5dConjModPt qt)) - Lc h =
        star (f (g5dConjModPt qt + g5dConjModPt h) - f (g5dConjModPt qt) - L (g5dConjModPt h)) := by
      rw [g5d_conjModPt_add]; simp [Lc]
    rw [hEq, norm_star, ← g5d_conjModPt_norm h]
    exact hh
  exact congrArg (fun M : G1ModPt →L[ℂ] ℂ => M v) hLc.fderiv

private theorem g5d_modFormConj_analytic {d : ℤ} {f : G1ModForm}
    (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := by
  have hMem : ∀ qt ∈ g1ConeDom Set.univ, g5dConjModPt qt ∈ g1ConeDom Set.univ := fun qt hqt =>
    ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    exact g5d_conjModPt_analyticAt ((hf.2.2.2.1 r).1 (g5dConjModPt qt) (hMem qt hqt))
  · intro qt hqt c hc
    have hsm : g5dConjModPt (qt.1, c * qt.2) = ((g5dConjModPt qt).1, star c * (g5dConjModPt qt).2) := by
      simp [g5dConjModPt]
    change star (g1ModPiece f r (g5dConjModPt (qt.1, c * qt.2))) = _
    rw [hsm, (hf.2.2.2.1 r).2 (g5dConjModPt qt) (hMem qt hqt) (star c) (star_ne_zero.mpr hc),
      star_mul', star_zpow₀, star_star]
    rfl
  · intro K hK hKW
    have hcont : Continuous g5dConjModPt := by
      have h1 : Continuous (fun qt : G1ModPt => (![star (qt.1 1), star (qt.1 0)] : G1Q)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
          · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)
      exact h1.prodMk (continuous_star.comp continuous_snd)
    have hKc : IsCompact (g5dConjModPt '' K) := hK.image hcont
    have hKs : g5dConjModPt '' K ⊆ g1ConeDom Set.univ := by rintro _ ⟨qt, hqt, rfl⟩; exact hMem qt (hKW hqt)
    obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 _ hKc hKs
    refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
    change ‖star (f r (g5dConjModPt qt).1 (g5dConjModPt qt).2)‖ ≤ _
    rw [norm_star]; exact hG r (g5dConjModPt qt) ⟨qt, hqt, rfl⟩

private theorem g5d_modFormConj_g1Act (hG1 : T_g_1_local_model_v1)
    {m d : ℤ} {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P)
    (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    g1ModEqOn (g1ConeDom Set.univ) (g5ModFormConj (g1Act m P f))
      (g1Act m (g5dSwapSym (f1ZConj P)) (g5ModFormConj f)) := by
  have hOW : IsOpen (g1ConeDom Set.univ) := hf.1
  have hMemW : ∀ qt ∈ g1ConeDom Set.univ, g5dConjModPt qt ∈ g1ConeDom Set.univ := fun qt hqt =>
    ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  have hModDirCongr : ∀ (v : G1ModPt) (k : ℕ) {g1 g2 : G1ModPt → ℂ},
      Set.EqOn g1 g2 (g1ConeDom Set.univ) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g1) ((fun h z => fderiv ℂ h z v)^[k] g2) (g1ConeDom Set.univ) := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro g1 g2 h qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun L : G1ModPt →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih h)))
  have hModDirAna : ∀ (v : G1ModPt) (k : ℕ) {g : G1ModPt → ℂ},
      AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] g) (g1ConeDom Set.univ) := by
    intro v k; induction k with
    | zero => intro _ hg; exact hg
    | succ k ih =>
      intro g hg; rw [Function.iterate_succ']
      exact fun qt hqt => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih hg qt hqt).fderiv
  have hModConjIter : ∀ (v : G1ModPt) (k : ℕ) {g : G1ModPt → ℂ},
      AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (g (g5dConjModPt z))))
        (fun z => star (((fun h x => fderiv ℂ h x (g5dConjModPt v))^[k] g) (g5dConjModPt z))) (g1ConeDom Set.univ) := by
    intro v k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih hg)))
      have hgk := hModDirAna (g5dConjModPt v) k hg (g5dConjModPt qt) (hMemW qt hqt)
      exact h1.trans (g5d_conjModPt_fderiv hgk.differentiableAt v)
  have hDqCommIter : ∀ (k l : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn ((g1ModDq 0)^[k] ((g1ModDq 1)^[l] g)) ((g1ModDq 1)^[l] ((g1ModDq 0)^[k] g)) (g1ConeDom Set.univ) := by
    intro k l; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ihk =>
      have hstep : ∀ (n : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
          Set.EqOn (g1ModDq 0 ((g1ModDq 1)^[n] g)) ((g1ModDq 1)^[n] (g1ModDq 0 g)) (g1ConeDom Set.univ) := by
        intro n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
          intro g hg qt hqt
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hgn : AnalyticOnNhd ℂ ((g1ModDq 1)^[n] g) (g1ConeDom Set.univ) :=
            hModDirAna (Pi.single 1 1, 0) n hg
          have hc : g1ModDq 0 (g1ModDq 1 ((g1ModDq 1)^[n] g)) qt = g1ModDq 1 (g1ModDq 0 ((g1ModDq 1)^[n] g)) qt :=
            (hG1.1.1 (g1ConeDom Set.univ) _ hOW hf.2.2.1 hgn qt hqt).2.2.2.1
          have heq := hModDirCongr (Pi.single 1 1, 0) 1 (ihn hg) hqt
          exact hc.trans heq
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := hModDirCongr (Pi.single 0 1, 0) 1 (ihk hg) hqt
      have hgk : AnalyticOnNhd ℂ ((g1ModDq 0)^[k] g) (g1ConeDom Set.univ) := hModDirAna _ k hg
      exact h1.trans (hstep l hgk hqt)
  have hIterQConj : ∀ (b0 b1 : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1ModIterQ ![b0, b1] (fun z => star (g (g5dConjModPt z))))
        (fun z => star (g1ModIterQ ![b1, b0] g (g5dConjModPt z))) (g1ConeDom Set.univ) := by
    intro b0 b1 g hg qt hqt
    have hv0 : g5dConjModPt (Pi.single 0 1, 0) = (Pi.single 1 1, 0) := by
      apply Prod.ext
      · funext i; fin_cases i <;> simp [g5dConjModPt]
      · simp [g5dConjModPt]
    have hv1 : g5dConjModPt (Pi.single 1 1, 0) = (Pi.single 0 1, 0) := by
      apply Prod.ext
      · funext i; fin_cases i <;> simp [g5dConjModPt]
      · simp [g5dConjModPt]
    have hDqEq : ∀ j : Fin 2, g1ModDq j = fun h z => fderiv ℂ h z (Pi.single j 1, 0) := fun _ => rfl
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : Set.EqOn ((g1ModDq 0)^[b0] (fun z => star (g (g5dConjModPt z))))
        (fun z => star (((g1ModDq 1)^[b0] g) (g5dConjModPt z))) (g1ConeDom Set.univ) := by
      rw [hDqEq 0, hDqEq 1]
      simpa [hv0] using hModConjIter (Pi.single 0 1, 0) b0 hg
    have hg0 : AnalyticOnNhd ℂ ((g1ModDq 1)^[b0] g) (g1ConeDom Set.univ) := hModDirAna _ b0 hg
    have h1a := hModDirCongr (Pi.single 1 1, 0) b1 h0 hqt
    have h1b : (g1ModDq 1)^[b1] (fun z => star (((g1ModDq 1)^[b0] g) (g5dConjModPt z))) qt =
        star (((g1ModDq 0)^[b1] ((g1ModDq 1)^[b0] g)) (g5dConjModPt qt)) := by
      change ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[b1]
          (fun z => star (((g1ModDq 1)^[b0] g) (g5dConjModPt z)))) qt =
        star (((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[b1] ((g1ModDq 1)^[b0] g)) (g5dConjModPt qt))
      simpa [hv1] using hModConjIter (Pi.single 1 1, 0) b1 hg0 hqt
    have hcomm := congrArg star (hDqCommIter b1 b0 hg (hMemW qt hqt))
    exact h1a.trans (h1b.trans hcomm)
  have hWeylZAna : ∀ {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      AnalyticOnNhd ℂ (g1WeylZ g) (g1ConeDom Set.univ) := by
    intro g hg qt hqt
    have hdt : AnalyticAt ℂ (g1ModDt g) qt :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : G1ModPt)).analyticAt _).comp (hg qt hqt).fderiv
    have hinv : AnalyticAt ℂ (fun x : G1ModPt => (1 : ℂ) / (2 * x.2)) qt :=
      analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero (by norm_num) hqt.2)
    exact hdt.neg.add (hinv.mul (hg qt hqt))
  have hWeylZConj : ∀ (h : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1WeylZ^[h] (fun z => star (g (g5dConjModPt z))))
        (fun z => star ((g1WeylZ^[h] g) (g5dConjModPt z))) (g1ConeDom Set.univ) := by
    intro h; induction h with
    | zero => intro _ _ _ _; rfl
    | succ h ih =>
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hgh : AnalyticOnNhd ℂ (g1WeylZ^[h] g) (g1ConeDom Set.univ) := by
        clear ih hqt qt; induction h with
        | zero => exact hg
        | succ k ihk => rw [Function.iterate_succ']; exact hWeylZAna ihk
      have hcongr : g1WeylZ (g1WeylZ^[h] (fun z => star (g (g5dConjModPt z)))) qt =
          g1WeylZ (fun z => star ((g1WeylZ^[h] g) (g5dConjModPt z))) qt := by
        have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1))
          (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih hg)))
        change -(fderiv ℂ (g1WeylZ^[h] (fun z => star (g (g5dConjModPt z)))) qt (0, 1)) +
            1 / (2 * qt.2) * (g1WeylZ^[h] (fun z => star (g (g5dConjModPt z)))) qt =
          -(fderiv ℂ (fun z => star ((g1WeylZ^[h] g) (g5dConjModPt z))) qt (0, 1)) +
            1 / (2 * qt.2) * star ((g1WeylZ^[h] g) (g5dConjModPt qt))
        rw [hfd, ih hg hqt]
      rw [hcongr]
      have hvt : g5dConjModPt (0, 1) = (0, 1) := by
        apply Prod.ext
        · funext i; fin_cases i <;> simp [g5dConjModPt]
        · simp [g5dConjModPt]
      have hdt := g5d_conjModPt_fderiv (hgh (g5dConjModPt qt) (hMemW qt hqt)).differentiableAt (0, 1)
      rw [hvt] at hdt
      change -(fderiv ℂ (fun z => star ((g1WeylZ^[h] g) (g5dConjModPt z))) qt (0, 1)) +
          1 / (2 * qt.2) * star ((g1WeylZ^[h] g) (g5dConjModPt qt)) =
        star (-(fderiv ℂ (g1WeylZ^[h] g) (g5dConjModPt qt) (0, 1)) +
          1 / (2 * (g5dConjModPt qt).2) * (g1WeylZ^[h] g) (g5dConjModPt qt))
      rw [hdt]
      simp [g5dConjModPt]
  have hOTube : IsOpen (g1Tube Set.univ 1 1) := hP.2.1
  have hTubeConj : ∀ z ∈ g1Tube Set.univ 1 1, g5ConjPhasePt z ∈ g1Tube Set.univ 1 1 := fun z hz => by
    refine ⟨star_ne_zero.mpr hz.1, Set.mem_univ _, ?_, ?_, ?_⟩
    · simpa [g5ConjPhasePt, conjVec, norm_star] using hz.2.2.1
    · simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.1
    · simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.2
  have hTubeSwap : ∀ z ∈ g1Tube Set.univ 1 1, g5dSwapPhase z ∈ g1Tube Set.univ 1 1 := fun z hz =>
    ⟨hz.1, Set.mem_univ _, hz.2.2.1, hz.2.2.2.2, hz.2.2.2.1⟩
  have hTubeConjEq : f1ConjPhaseSet (g1Tube Set.univ 1 1) = g1Tube Set.univ 1 1 := by
    ext z; constructor
    · intro hz; simpa [g5d_conjPhasePt_invol] using hTubeConj (g5ConjPhasePt z) hz
    · intro hz; exact hTubeConj z hz
  have hTayConj : ∀ (l h b0 b1 : ℕ) (q : G1Q),
      g1SymTaylorCoeff m (g5dSwapSym (f1ZConj P)) l h ![b0, b1] q =
        star (g1SymTaylorCoeff m P l h ![b1, b0] ![star (q 1), star (q 0)]) := by
    intro l h b0 b1 q
    have hPconj_ana : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZConj P) := by
      rw [← hTubeConjEq]; exact g5d_f1ZIsAnalytic_conj hP
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube Set.univ 1 1 :=
      ⟨by norm_num, Set.mem_univ _, by simp, by simp, by simp⟩
    have hv0 : g5dSwapPhase (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
    have hv1 : g5dSwapPhase (0, Pi.single 1 1) = (0, Pi.single 2 1) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
    have hv2 : g5dSwapPhase (0, Pi.single 2 1) = (0, Pi.single 1 1) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5dSwapPhase])
    have hPc_f : AnalyticOnNhd ℂ (f1ZPiece (f1ZConj P) (m - (l : ℤ))) (g1Tube Set.univ 1 1) :=
      (hPconj_ana.2.2.2.1 l).1
    have hP_f : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (g1Tube Set.univ 1 1) :=
      (hP.2.2.2.1 l).1
    -- Step 1: pull g5dSwapPhase out of (f1DY 0)^[h] (f1DP 1)^[b0] (f1DP 2)^[b1]
    have hDPeq : ∀ j : Fin 3, f1DP j = fun h z => fderiv ℂ h z (0, Pi.single j 1) := fun _ => rfl
    have hpiece_sw : f1ZPiece (g5dSwapSym (f1ZConj P)) (m - (l : ℤ)) =
        fun z => f1ZPiece (f1ZConj P) (m - (l : ℤ)) (g5dSwapPhase z) := by
      funext ⟨y, p⟩; rfl
    have hs1 : Set.EqOn ((f1DP 2)^[b1] (f1ZPiece (g5dSwapSym (f1ZConj P)) (m - (l : ℤ))))
        (fun z => ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (g5dSwapPhase z)) (g1Tube Set.univ 1 1) := by
      rw [hpiece_sw, hDPeq 2, hDPeq 1]
      simpa [hv2] using g5d_swap_dirD_iter hOTube hTubeSwap (0, Pi.single 2 1) b1 hPc_f
    have hs1_ana : AnalyticOnNhd ℂ ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (g1Tube Set.univ 1 1) :=
      g5d_dirD_iter_analyticOnNhd _ b1 hPc_f
    have hs2 : Set.EqOn ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (g5dSwapSym (f1ZConj P)) (m - (l : ℤ)))))
        (fun z => ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (g5dSwapPhase z))
        (g1Tube Set.univ 1 1) := fun z hz => by
      have ha := g5d_dirD_iter_congr hOTube (0, Pi.single 1 1) b0 hs1 hz
      have hb := g5d_swap_dirD_iter hOTube hTubeSwap (0, Pi.single 1 1) b0 hs1_ana hz
      rw [hv1] at hb; exact ha.trans hb
    have hs2_ana : AnalyticOnNhd ℂ ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
        (g1Tube Set.univ 1 1) := g5d_dirD_iter_analyticOnNhd _ b0 hs1_ana
    have hs3a := g5d_dirD_iter_congr hOTube (Pi.single 0 1, 0) h hs2 hpt
    have hs3b := g5d_swap_dirD_iter hOTube hTubeSwap (Pi.single 0 1, 0) h hs2_ana hpt
    rw [hv0] at hs3b
    -- Step 2: commute (f1DP 2)^[b0] and (f1DP 1)^[b1]
    have hsw_comm : Set.EqOn ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
        ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (g1Tube Set.univ 1 1) :=
      g5d_dirD_iter_comm hOTube (0, Pi.single 2 1) (0, Pi.single 1 1) b0 b1 hPc_f
    have hs3c := g5d_dirD_iter_congr hOTube (Pi.single 0 1, 0) h hsw_comm (hTubeSwap _ hpt)
    -- Step 3: pull f1ZConj out of (f1DY 0)^[h] (f1DP 1)^[b1] (f1DP 2)^[b0]
    have hc1 : Set.EqOn ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))
        (fun z => star (((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))) (g5ConjPhasePt z))) (g1Tube Set.univ 1 1) := by
      intro z hz
      have hz' : z ∈ f1ConjPhaseSet (g1Tube Set.univ 1 1) := by rwa [hTubeConjEq]
      exact g5d_conj_dirD_iter hOTube (v := (0, Pi.single 2 1))
        (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])) b0 hP_f z hz'
    have hc1_ana : AnalyticOnNhd ℂ ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))) (g1Tube Set.univ 1 1) :=
      g5d_dirD_iter_analyticOnNhd _ b0 hP_f
    have hc2 : Set.EqOn ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
        (fun z => star (((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))
        (g1Tube Set.univ 1 1) := fun z hz => by
      have ha := g5d_dirD_iter_congr hOTube (0, Pi.single 1 1) b1 hc1 hz
      have hz' : z ∈ f1ConjPhaseSet (g1Tube Set.univ 1 1) := by rwa [hTubeConjEq]
      have hb := g5d_conj_dirD_iter hOTube (v := (0, Pi.single 1 1))
        (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])) b1 hc1_ana z hz'
      exact ha.trans hb
    have hc2_ana : AnalyticOnNhd ℂ ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))))
        (g1Tube Set.univ 1 1) := g5d_dirD_iter_analyticOnNhd _ b1 hc1_ana
    have hc3a := g5d_dirD_iter_congr hOTube (Pi.single 0 1, 0) h hc2 (hTubeSwap _ hpt)
    have hc3b := g5d_conj_dirD_iter hOTube (v := (Pi.single 0 1, 0))
      (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])) h hc2_ana
      (g5dSwapPhase (![0, q 0, q 1], ![1, 0, 0])) (by rw [hTubeConjEq]; exact hTubeSwap _ hpt)
    have hpt_eq : g5ConjPhasePt (g5dSwapPhase (![0, q 0, q 1], ![1, 0, 0])) =
        (![0, (![star (q 1), star (q 0)] : G1Q) 0, (![star (q 1), star (q 0)] : G1Q) 1], ![1, 0, 0]) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, g5dSwapPhase, conjVec])
    rw [hpt_eq] at hc3b
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_inv₀, star_natCast]
    have hmain : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (g5dSwapSym (f1ZConj P)) (m - (l : ℤ))))))
          (![0, q 0, q 1], ![1, 0, 0]) =
        star (((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))))
          (![0, (![star (q 1), star (q 0)] : G1Q) 0, (![star (q 1), star (q 0)] : G1Q) 1], ![1, 0, 0])) :=
      hs3a.trans (hs3b.trans (hs3c.trans (hc3a.trans hc3b)))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
    rw [hmain]; ring
  -- Assemble g5ModFormConj (g1Act m P f) = g1Act m (g5dSwapSym (f1ZConj P)) (g5ModFormConj f)
  intro r qt hqt
  change star (g1Act m P f r (g5dConjModPt qt).1 (g5dConjModPt qt).2) =
    g1Act m (g5dSwapSym (f1ZConj P)) (g5ModFormConj f) r qt.1 qt.2
  unfold g1Act
  simp only [star_sum]
  refine Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun l hl =>
    Finset.sum_congr rfl fun h hh => ?_
  have hle : r0 + l + h ≤ r := by
    have := Finset.mem_range.mp hr0; have := Finset.mem_range.mp hl; have := Finset.mem_range.mp hh; omega
  set N : ℕ := r - r0 - l - h
  have hN : r + 1 - r0 - l - h = N + 1 := by omega
  rw [hN, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b0 hb0 => ?_
  have hb0N : b0 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
  have hs1 : N + 1 - 1 - b0 = N - b0 := by omega
  have hs2 : r - r0 - l - h - (N - b0) = b0 := by omega
  have hs3 : r - r0 - l - h - b0 = N - b0 := by omega
  have hsum_b : N - b0 + b0 = b0 + (N - b0) := Nat.add_comm _ _
  have hq1 : (g5dConjModPt qt).1 = ![star (qt.1 1), star (qt.1 0)] := rfl
  rw [hs1, hs2, hs3, hsum_b, star_mul', hq1, ← hTayConj l h b0 (N - b0) qt.1]
  congr 1
  set s : ℤ := m - (l : ℤ) - ((b0 + (N - b0) : ℕ) : ℤ)
  have hf_r0 : AnalyticOnNhd ℂ (g1ModPiece f r0) (g1ConeDom Set.univ) := (hf.2.2.2.1 r0).1
  have hInner_ana : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) x)
      (g1ConeDom Set.univ) := fun x hx =>
    (analyticAt_snd.zpow hx.2).mul (hModDirAna _ b0 (hModDirAna _ (N - b0) hf_r0) x hx)
  have hInner_eq : Set.EqOn
      (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, N - b0] (g1ModPiece (g5ModFormConj f) r0) x)
      (fun x : G1ModPt => star ((g5dConjModPt x).2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) (g5dConjModPt x)))
      (g1ConeDom Set.univ) := fun x hx => by
    dsimp only
    have hqeq : g1ModPiece (g5ModFormConj f) r0 = fun z => star (g1ModPiece f r0 (g5dConjModPt z)) := rfl
    rw [hqeq, hIterQConj b0 (N - b0) hf_r0 hx]
    simp [g5dConjModPt, star_mul', star_zpow₀]
  have hWeylCongr : ∀ (k : ℕ) {g1 g2 : G1ModPt → ℂ}, Set.EqOn g1 g2 (g1ConeDom Set.univ) →
      Set.EqOn (g1WeylZ^[k] g1) (g1WeylZ^[k] g2) (g1ConeDom Set.univ) := by
    intro k; induction k with
    | zero => intro _ _ he; exact he
    | succ k ihk =>
      intro g1 g2 he x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1))
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hx) (ihk he)))
      change -(fderiv ℂ (g1WeylZ^[k] g1) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g1 x) =
        -(fderiv ℂ (g1WeylZ^[k] g2) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g2 x)
      rw [hfd, ihk he hx]
  have h1 := hWeylCongr h hInner_eq hqt
  have h2 := hWeylZConj h hInner_ana hqt
  exact (h1.trans h2).symm

/-! ### Part 3: Main Theorem Assembly (`S_g_5d_coupled_lorentz_op_lift_v1_v1`) -/

theorem S_g_5d_coupled_lorentz_op_lift_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG3 : T_g_3_moving_modules_and_framing_v1)
    (hT57 : T_5_7_calibrated_affine_equivalence_v1)
    (hT84 : T_8_4_real_spin_arrows_v1) :
    T_g_5d_coupled_lorentz_op_lift_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Clause (1): Conjugate microdifferential algebra functor f1ZConj & distinction from formal adjoint ^*.
    refine ⟨fun P => by funext d y p; simp [f1ZConj, g5d_conjVec_invol],
      g5d_conjPhasePt_invol,
      fun m => by
        funext r q t
        unfold g5ModFormConj
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_star]
        congr 1; funext i; fin_cases i <;> simp,
      fun P Q => by funext d y p; simp [f1ZConj, f1ZAdd],
      fun c P => by funext d y p; simp [f1ZConj, f1ZSmul],
      g5d_f1ZConj_one,
      fun _ _ _ hP => g5d_f1ZIsAnalytic_conj hP,
      fun _ P hP => ⟨fun d hd q hq => by
          change star (P d (conjVec q.1) (conjVec q.2)) = 0
          rw [hP.1 d hd (conjVec q.1, conjVec q.2) hq, star_zero],
        fun q hq => by
          change star (P 0 (conjVec q.1) (conjVec q.2)) = 1
          rw [hP.2 (conjVec q.1, conjVec q.2) hq, star_one]⟩,
      fun _ _ _ _ _ hP hQ => g5d_f1ZConj_prod hP hQ,
      fun _ _ _ hP => g5d_f1ZConj_adjoint hP,
      fun _ _ hT => g5d_normUnit_conj hF1 hT,
      ?_, ?_, ?_⟩
    · simp [f1ZConj, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
    · simp [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact,
        f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1DropOne]
    · intro hEq
      have h0 := congrFun (congrFun (congrFun hEq 0) 0) ![1, 0, 0]
      simp [f1ZConj, f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact,
        f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1DropOne] at h0
      have hIm := congrArg Complex.im h0
      norm_num at hIm
  · -- Clause (2): Coupled Lorentz antilinear operator lift J_U, unique Z_U, and reality equivalence.
    refine ⟨?_, ?_⟩
    · -- (2a) Unique holomorphic normalized unitary Z_U, Z_cU obeying eq:gg-op-real-square
      intro E _ _ _ Ω_μ D_sq D_sqSwap J_U J_cU EJ_U hOΩ hOD hCD hDsect hODs hCDs hDsSect
        ψ_sq ψ_sqSwap hOps hDiffs hCoords Z_U Z_cU
      have hF8_sq := hF8.2.2.2.2.2.2 E Ω_μ D_sq ψ_sq hOΩ hOD hCD hDsect
        (fun μ hμ => (hOps μ hμ).2.1) (fun a => (hDiffs a).1)
      have hF8_sw := hF8.2.2.2.2.2.2 E Ω_μ D_sqSwap ψ_sqSwap hOΩ hODs hCDs hDsSect
        (fun μ hμ => (hOps μ hμ).2.2) (fun a => (hDiffs a).2)
      refine ⟨hF8_sq.1, hF8_sw.1, fun μ hμ => ?_⟩
      have hsq_μ := hF8_sq.2.2.1 μ hμ
      have hsw_μ := hF8_sw.2.2.1 μ hμ
      have hZU_ana : f1ZIsAnalytic 0 D_sq (Z_U μ) :=
        ⟨fun d hd q hq => hsq_μ.1.1 d hd q hq, hOD, hCD,
          fun r => ⟨fun q hq => ((hF8_sq.1.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp
              (f := fun z : F1PhasePt => (μ, z)) (analyticAt_const.prod analyticAt_id),
            fun q hq c hc => (hF8_sq.1.1.2.2.2.2 r).2 μ hμ q hq c hc⟩,
          fun K hK hKD => by
            obtain ⟨M, A, _, _, hG⟩ := hF8_sq.1.2 {μ} K isCompact_singleton
              (Set.singleton_subset_iff.mpr hμ) hK hKD
            exact ⟨M, A, hG μ (Set.mem_singleton μ)⟩⟩
      have hZcU_ana : f1ZIsAnalytic 0 D_sqSwap (Z_cU μ) :=
        ⟨fun d hd q hq => hsw_μ.1.1 d hd q hq, hODs, hCDs,
          fun r => ⟨fun q hq => ((hF8_sw.1.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp
              (f := fun z : F1PhasePt => (μ, z)) (analyticAt_const.prod analyticAt_id),
            fun q hq c hc => (hF8_sw.1.1.2.2.2.2 r).2 μ hμ q hq c hc⟩,
          fun K hK hKD => by
            obtain ⟨M, A, _, _, hG⟩ := hF8_sw.1.2 {μ} K isCompact_singleton
              (Set.singleton_subset_iff.mpr hμ) hK hKD
            exact ⟨M, A, hG μ (Set.mem_singleton μ)⟩⟩
      have hZU_unit : g5IsNormalizedUnitary D_sq (Z_U μ) :=
        ⟨hZU_ana, hsq_μ.1, hsq_μ.2.1, hsq_μ.2.2.1⟩
      have hZcU_unit : g5IsNormalizedUnitary D_sqSwap (Z_cU μ) :=
        ⟨hZcU_ana, hsw_μ.1, hsw_μ.2.1, hsw_μ.2.2.1⟩
      have hJU_map := (hOps μ hμ).1
      have hZU_conj_unit : g5IsNormalizedUnitary (f1ConjPhaseSet D_sq) (f1ZConj (Z_U μ)) :=
        g5d_normUnit_conj hF1 hZU_unit
      -- Prove J_U μ (f1ZConj (Z_U μ)) is normalized unitary on D_sqSwap
      have hJU_Z_unit : g5IsNormalizedUnitary D_sqSwap (J_U μ (f1ZConj (Z_U μ))) := by
        have hana := (hJU_map.2.2.2.2.1 0 (f1ZConj (Z_U μ)) hZU_conj_unit.1).1
        have hsub_neg1 : f1ZIsAnalytic (-1) (f1ConjPhaseSet D_sq)
            (f1ZSub (f1ZConj (Z_U μ)) f1ZOne) :=
          g5d_f1ZIsAnalytic_sub_one_neg1 hZU_conj_unit.1 hZU_conj_unit.2.1
        have hJsub_neg1 := (hJU_map.2.2.2.2.1 (-1) _ hsub_neg1).1
        have hEqSum : f1ZEqOn (f1ConjPhaseSet D_sq) (f1ZConj (Z_U μ))
            (f1ZAdd f1ZOne (f1ZSub (f1ZConj (Z_U μ)) f1ZOne)) :=
          fun d q _ => by simp [f1ZAdd, f1ZSub]
        have hFirst : f1FirstUnitClass D_sqSwap (J_U μ (f1ZConj (Z_U μ))) := by
          refine ⟨hana.1, fun q hq => ?_⟩
          have h1 := hJU_map.1 _ _ hEqSum 0 q hq
          have h2 := hJU_map.2.2.1 f1ZOne (f1ZSub (f1ZConj (Z_U μ)) f1ZOne) 0 q hq
          have h3 := hJU_map.2.1 0 q hq
          have h4 := hJsub_neg1.1 0 (by omega) q hq
          rw [h1, h2]
          change J_U μ f1ZOne 0 q.1 q.2 + J_U μ (f1ZSub (f1ZConj (Z_U μ)) f1ZOne) 0 q.1 q.2 = 1
          rw [h3, h4, add_zero]
          simp [f1ZOne, f1OfDrop, f1DropOne]
        have hZcs := (g5d_f1ZAdjoint_props hF1 hZU_conj_unit).1
        have hAdjJ : f1ZEqOn D_sqSwap (f1ZAdjoint 0 (J_U μ (f1ZConj (Z_U μ))))
            (J_U μ (f1ZAdjoint 0 (f1ZConj (Z_U μ)))) :=
          fun d q hq => (hJU_map.2.2.2.2.2.2 0 _ hZU_conj_unit.1 d q hq).symm
        refine ⟨hana, hFirst, ?_, ?_⟩
        · intro d q hq
          calc f1ZProd 0 0 (f1ZAdjoint 0 (J_U μ (f1ZConj (Z_U μ)))) (J_U μ (f1ZConj (Z_U μ))) d q.1 q.2
              = f1ZProd 0 0 (J_U μ (f1ZAdjoint 0 (f1ZConj (Z_U μ)))) (J_U μ (f1ZConj (Z_U μ))) d q.1 q.2 :=
                g5d_f1ZProd_congr hODs 0 0 hAdjJ (fun _ _ _ => rfl) d q hq
            _ = J_U μ (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZConj (Z_U μ))) (f1ZConj (Z_U μ))) d q.1 q.2 :=
                (hJU_map.2.2.2.2.2.1 0 0 _ _ hZcs.1 hZU_conj_unit.1 d q hq).symm
            _ = J_U μ f1ZOne d q.1 q.2 := hJU_map.1 _ _ hZU_conj_unit.2.2.1 d q hq
            _ = f1ZOne d q.1 q.2 := hJU_map.2.1 d q hq
        · intro d q hq
          calc f1ZProd 0 0 (J_U μ (f1ZConj (Z_U μ))) (f1ZAdjoint 0 (J_U μ (f1ZConj (Z_U μ)))) d q.1 q.2
              = f1ZProd 0 0 (J_U μ (f1ZConj (Z_U μ))) (J_U μ (f1ZAdjoint 0 (f1ZConj (Z_U μ)))) d q.1 q.2 :=
                g5d_f1ZProd_congr hODs 0 0 (fun _ _ _ => rfl) hAdjJ d q hq
            _ = J_U μ (f1ZProd 0 0 (f1ZConj (Z_U μ)) (f1ZAdjoint 0 (f1ZConj (Z_U μ)))) d q.1 q.2 :=
                (hJU_map.2.2.2.2.2.1 0 0 _ _ hZU_conj_unit.1 hZcs.1 d q hq).symm
            _ = J_U μ f1ZOne d q.1 q.2 := hJU_map.1 _ _ hZU_conj_unit.2.2.2 d q hq
            _ = f1ZOne d q.1 q.2 := hJU_map.2.1 d q hq
      -- Prove J_U μ (f1ZConj (Z_U μ)) = Z_cU μ on D_sqSwap via g5d_ad_eq_imp_unit_eq
      have hJU_Z_eq : f1ZEqOn D_sqSwap (J_U μ (f1ZConj (Z_U μ))) (Z_cU μ) := by
        refine g5d_ad_eq_imp_unit_eq hF1 hF8 hODs hCDs hDsSect hJU_Z_unit hZcU_unit fun a => ?_
        obtain ⟨P_a, hPa_ana, hPa_y⟩ := hCoords μ hμ a
        have hPa_conj := g5d_f1ZIsAnalytic_conj hPa_ana
        have hZUs := (g5d_f1ZAdjoint_props hF1 hZU_unit).1
        have hZUcs := (g5d_f1ZAdjoint_props hF1 hZU_conj_unit).1
        have hZP_ana : f1ZIsAnalytic 0 D_sq (f1ZProd 0 0 (Z_U μ) P_a) := by
          simpa using g5d_f1ZProd_analytic hF1 hZU_unit.1 hPa_ana
        have hZcPc_ana : f1ZIsAnalytic 0 (f1ConjPhaseSet D_sq)
            (f1ZProd 0 0 (f1ZConj (Z_U μ)) (f1ZConj P_a)) := by
          simpa using g5d_f1ZProd_analytic hF1 hZU_conj_unit.1 hPa_conj
        have hConj_ad : f1ZEqOn (f1ConjPhaseSet D_sq) (f1ZConj (ψ_sq μ P_a))
            (g5Ad (f1ZConj (Z_U μ)) 0 (f1ZConj P_a)) := by
          intro d q hq
          have h1 : f1ZConj (ψ_sq μ P_a) d q.1 q.2 = f1ZConj (g5Ad (Z_U μ) 0 P_a) d q.1 q.2 := by
            change star (ψ_sq μ P_a d (conjVec q.1) (conjVec q.2)) = _
            rw [hsq_μ.2.2.2.2.1 0 P_a hPa_ana d (conjVec q.1, conjVec q.2) hq]; rfl
          have h2 : f1ZConj (g5Ad (Z_U μ) 0 P_a) d q.1 q.2 =
              f1ZProd 0 0 (f1ZConj (f1ZProd 0 0 (Z_U μ) P_a)) (f1ZConj (f1ZAdjoint 0 (Z_U μ))) d q.1 q.2 :=
            g5d_f1ZConj_prod hZP_ana hZUs.1 d q hq
          have h3 : f1ZProd 0 0 (f1ZConj (f1ZProd 0 0 (Z_U μ) P_a)) (f1ZConj (f1ZAdjoint 0 (Z_U μ))) d q.1 q.2 =
              g5Ad (f1ZConj (Z_U μ)) 0 (f1ZConj P_a) d q.1 q.2 :=
            g5d_f1ZProd_congr (g5d_conjPhaseSet_open hOD) 0 0
              (g5d_f1ZConj_prod hZU_unit.1 hPa_ana) (g5d_f1ZConj_adjoint hZU_unit.1) d q hq
          exact h1.trans (h2.trans h3)
        have hJ_ad : f1ZEqOn D_sqSwap (J_U μ (f1ZConj (ψ_sq μ P_a)))
            (g5Ad (J_U μ (f1ZConj (Z_U μ))) 0 (f1ZCoordY a)) := by
          intro d q hq
          have h1 := hJU_map.1 _ _ hConj_ad d q hq
          have h2 := hJU_map.2.2.2.2.2.1 0 0 _ _ hZcPc_ana hZUcs.1 d q hq
          have h3 : f1ZProd 0 0 (J_U μ (f1ZProd 0 0 (f1ZConj (Z_U μ)) (f1ZConj P_a)))
              (J_U μ (f1ZAdjoint 0 (f1ZConj (Z_U μ)))) d q.1 q.2 =
              g5Ad (J_U μ (f1ZConj (Z_U μ))) 0 (J_U μ (f1ZConj P_a)) d q.1 q.2 :=
            g5d_f1ZProd_congr hODs 0 0
              (hJU_map.2.2.2.2.2.1 0 0 _ _ hZU_conj_unit.1 hPa_conj)
              (hJU_map.2.2.2.2.2.2 0 _ hZU_conj_unit.1) d q hq
          have h4 : g5Ad (J_U μ (f1ZConj (Z_U μ))) 0 (J_U μ (f1ZConj P_a)) d q.1 q.2 =
              g5Ad (J_U μ (f1ZConj (Z_U μ))) 0 (f1ZCoordY a) d q.1 q.2 :=
            g5d_f1ZProd_congr hODs 0 0 (g5d_f1ZProd_congr hODs 0 0 (fun _ _ _ => rfl) hPa_y)
              (fun _ _ _ => rfl) d q hq
          exact h1.trans (h2.trans (h3.trans h4))
        have hSwap_eq : f1ZEqOn D_sqSwap (J_U μ (f1ZConj (ψ_sq μ P_a)))
            (g5Ad (Z_cU μ) 0 (f1ZCoordY a)) := by
          have hSwLoc := (hOps μ hμ).2.2 D_sqSwap Set.Subset.rfl hODs hCDs
          intro d q hq
          have h1 : J_U μ (f1ZConj (ψ_sq μ P_a)) d q.1 q.2 =
              ψ_sqSwap μ (J_U μ (f1ZConj P_a)) d q.1 q.2 := rfl
          have h2 := hSwLoc.1 _ _ hPa_y d q hq
          have h3 := hsw_μ.2.2.2.2.1 0 (f1ZCoordY a) (g5d_f1ZIsAnalytic_coordY a hODs hCDs) d q hq
          exact h1.trans (h2.trans h3)
        intro d q hq
        exact (hJ_ad d q hq).symm.trans (hSwap_eq d q hq)
      refine ⟨⟨hZU_unit, hZcU_unit, fun m P hP => hsq_μ.2.2.2.2.1 m P hP, hJU_Z_eq⟩, ?_, ?_⟩
      · intro W hW hWad
        refine g5d_ad_eq_imp_unit_eq hF1 hF8 hOD hCD hDsect hW hZU_unit fun a => ?_
        have hy := g5d_f1ZIsAnalytic_coordY a hOD hCD
        intro d q hq
        exact (hWad 0 (f1ZCoordY a) hy d q hq).symm.trans (hsq_μ.2.2.2.2.1 0 (f1ZCoordY a) hy d q hq)
      · intro W' hW' hW'ad
        refine g5d_ad_eq_imp_unit_eq hF1 hF8 hODs hCDs hDsSect hW' hZcU_unit fun a => ?_
        have hy := g5d_f1ZIsAnalytic_coordY a hODs hCDs
        intro d q hq
        exact (hW'ad 0 (f1ZCoordY a) hy d q hq).symm.trans (hsw_μ.2.2.2.2.1 0 (f1ZCoordY a) hy d q hq)
    · -- (2b) Complex Λ ↦ star Λ conjugation, full 5-way Lorentzian reality equivalence retaining
      --      IsLorentzRealRecordPair (T_5_7 Clause 3), and Prop 8.4 real Lorentz physical arrows (T_8_4)
      refine ⟨?_, ?_, hT84.1, hT84.2.1, hT84.2.2.2.1⟩
      · intro Λ ι O hO
        have hC := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact ⟨hT57.2.2.2.2.1 Λ ι (opToCalibratedAffine O) hC,
          hT57.2.2.1 ι (opToCalibratedAffine O),
          fun g hg => hT57.2.2.2.2.2.1 ι (opToCalibratedAffine O) g hg⟩
      · intro Λ ι O hO g hg
        have hC := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact hT57.2.2.2.2.2.2.2.2.2 Λ ι (opToCalibratedAffine O) hC g hg
  · -- Clause (3): Compatible Lorentz root calibration, real null-direction locus, and single-factor contrast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [g5RulingSwapMatrix, Matrix.det_fin_two]
    · intro eta
      constructor
      · intro ⟨hsq, _⟩
        have hI : eta ^ 2 = Complex.I ^ 2 := by rw [hsq, Complex.I_sq]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hI
      · rintro (rfl | rfl)
        · exact ⟨Complex.I_sq, by simp⟩
        · exact ⟨by rw [neg_sq, Complex.I_sq], by simp⟩
    · exact ⟨Complex.I_sq, by simp⟩
    · intro ⟨a, b, c, d⟩; simp [conjQuadricPt]
    · intro ⟨z1, z2⟩; simp [conjAngular]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h0
        have h1 := congrArg Prod.fst h0
        simp [f1CalibratedConePt] at h1
      · simp [f1CalibratedConePt]
      · simp [f1CalibratedConePt, conjQuadricPt]
    · simp [conjAngular]
    · intro ⟨z1, z2⟩ hz
      refine ⟨?_, rfl⟩
      intro hEq
      have h1 : -(star z1)⁻¹ = z1 := congrArg Prod.fst hEq
      have hmul : -(star z1)⁻¹ * star z1 = z1 * star z1 := congrArg (· * star z1) h1
      rw [neg_mul, inv_mul_cancel₀ (star_ne_zero.mpr hz)] at hmul
      have hns : (Complex.normSq z1 : ℂ) = -1 := by
        rw [Complex.star_def, Complex.mul_conj] at hmul; exact hmul.symm
      have hre := congrArg Complex.re hns
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
      have hnn : (0 : ℝ) ≤ Complex.normSq z1 := Complex.normSq_nonneg z1
      linarith
    · intro u; funext i; fin_cases i <;> simp [g5SingleFactorSpinorAntipodal]
    · refine ⟨![1, 0], ?_⟩
      intro hEq
      have h0 := congrFun hEq 0
      simp [g5SingleFactorSpinorAntipodal] at h0
      norm_num at h0
  · -- Clause (4): Framed Real module square j_{cU} ∘ j̄_U = Z_U · (-) & IsOpRealStructureV2 scaling rejection
    refine ⟨?_, ?_⟩
    · -- (4a) Acyclic buffered framed Real module square (U_U → U_cU → U_U0) via kernel Schur + Lemma G.1 division
      intro V_U0 V_U V_cU rZ_U0 rTheta_U0 rZ_U rTheta_U rZ_cU rTheta_cU J_cU J_U EJ_cU EJ_U Z_U j_cU j_U pt₀ q_cU s_cU s_U
        hOV0 hPV0 hNV0 hOV hV0U hOVc hrZ0 hrT0 hrZ0U hrT0U hrZc hrTc hpt0 hqc U_U0 U_U U_cU W_U0 W_U W_cU
        hJcU hJU hZU hSq hjcU hjU hEJ hs_prod hLead_cU hLead_U
      have hrZ : 0 < rZ_U := lt_of_lt_of_le hrZ0 hrZ0U
      have hrT : 0 < rTheta_U := lt_of_lt_of_le hrT0 hrT0U
      have hActU0 := hG1.2.2.2.1 V_U0 rZ_U0 rTheta_U0 hOV0 hrZ0 hrT0
      have ⟨hZUs, _⟩ := g5d_f1ZAdjoint_props hF1 hZU
      have ⟨hOU0, hCU0⟩ := g5d_g1Tube_open_conic hOV0 hrZ0 hrT0
      have ⟨hOU, hCU⟩ := g5d_g1Tube_open_conic hOV hrZ hrT
      have hTubeSub : U_U0 ⊆ U_U := fun pt hpt =>
        ⟨hpt.1, hV0U hpt.2.1, lt_of_lt_of_le hpt.2.2.1 hrZ0U,
          lt_of_lt_of_le hpt.2.2.2.1 hrT0U, lt_of_lt_of_le hpt.2.2.2.2 hrT0U⟩
      have hConeSub : W_U0 ⊆ W_U := fun qt hqt => ⟨hV0U hqt.1, hqt.2⟩
      let T : G1ModForm → G1ModForm :=
        fun f => g3ActDeg0 (f1ZAdjoint 0 Z_U) (j_cU (g5ModFormConj (j_U (g5ModFormConj f))))
      have hSemi : ∀ f g, g1ModEqOn W_U f g → g1ModEqOn W_U0 (T f) (T g) := fun f g hfg =>
        hActU0.2.1 0 _ _ _ _ (fun _ _ _ => rfl) (hjcU.1 _ _ (hjU.1 _ _ hfg))
      have hAna : ∀ d f, g1ModIsAnalytic d W_U f → g1ModIsAnalytic d W_U0 (T f) := fun d f hf => by
        simpa [T, g3ActDeg0] using hActU0.1 0 d (f1ZAdjoint 0 Z_U) _ hZUs.1 (hjcU.2.1 d _ (hjU.2.1 d f hf))
      have hSmul : ∀ d c f, g1ModIsAnalytic d W_U f →
          g1ModEqOn W_U0 (T (g1ModSmul c f)) (g1ModSmul c (T f)) := fun d c f hf => by
        have h1 := hjU.2.2.2.1 d c f hf
        have h2 := hjcU.1 _ _ h1
        have h3 := hjcU.2.2.2.1 d (star c) _ (hjU.2.1 d f hf)
        have h3' : g1ModEqOn W_U0 (j_cU (g5ModFormConj (g1ModSmul (star c) (j_U (g5ModFormConj f)))))
            (g1ModSmul c (j_cU (g5ModFormConj (j_U (g5ModFormConj f))))) := by
          simpa [star_star] using h3
        have h4 := hActU0.2.1 0 (f1ZAdjoint 0 Z_U) (f1ZAdjoint 0 Z_U) _ _ (fun _ _ _ => rfl)
          (fun r qt hqt => (h2 r qt hqt).trans (h3' r qt hqt))
        have h5 := hActU0.2.2.2.2.2.2.1 0 d c (f1ZAdjoint 0 Z_U) _ hZUs.1 (hjcU.2.1 d _ (hjU.2.1 d f hf))
        exact fun r qt hqt => (h4 r qt hqt).trans (h5 r qt hqt)
      have hInter : ∀ m d P f, f1ZIsAnalytic m U_U P → g1ModIsAnalytic d W_U f →
          g1ModEqOn W_U0 (T (g1Act m P f)) (g1Act m P (T f)) := fun m d P f hP hf => by
        have hP0 : f1ZIsAnalytic m U_U0 P := g5d_f1ZIsAnalytic_mono hOU0 hCU0 hTubeSub hP
        have hJP : f1ZIsAnalytic m U_cU (J_U (f1ZConj P)) :=
          (hJU.2.2.2.2.1 m _ (g5d_f1ZIsAnalytic_conj hP)).1
        have hJ2P : f1ZIsAnalytic m U_U0 (J_cU (f1ZConj (J_U (f1ZConj P)))) :=
          (hJcU.2.2.2.2.1 m _ (g5d_f1ZIsAnalytic_conj hJP)).1
        have hZ_inter : f1ZEqOn U_U0 (f1ZProd 0 m (f1ZAdjoint 0 Z_U) (g5Ad Z_U m P))
            (f1ZProd m 0 P (f1ZAdjoint 0 Z_U)) := by
          have hZP : f1ZIsAnalytic m U_U0 (f1ZProd 0 m Z_U P) := by
            simpa using g5d_f1ZProd_analytic hF1 hZU.1 hP0
          intro e q hq
          calc f1ZProd 0 m (f1ZAdjoint 0 Z_U) (g5Ad Z_U m P) e q.1 q.2
              = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 Z_U) (f1ZProd 0 m Z_U P)) (f1ZAdjoint 0 Z_U) e q.1 q.2 := by
                simpa [g5Ad] using (g5d_f1ZProd_assoc hF1 hZUs.1 hZP hZUs.1 e q hq).symm
            _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (f1ZAdjoint 0 Z_U) Z_U) P) (f1ZAdjoint 0 Z_U) e q.1 q.2 :=
                g5d_f1ZProd_congr hOU0 m 0
                  (fun e' z hz => by simpa using (g5d_f1ZProd_assoc hF1 hZUs.1 hZU.1 hP0 e' z hz).symm)
                  (fun _ _ _ => rfl) e q hq
            _ = f1ZProd m 0 (f1ZProd 0 m f1ZOne P) (f1ZAdjoint 0 Z_U) e q.1 q.2 :=
                g5d_f1ZProd_congr hOU0 m 0 (g5d_f1ZProd_congr hOU0 0 m hZU.2.2.1 (fun _ _ _ => rfl))
                  (fun _ _ _ => rfl) e q hq
            _ = f1ZProd m 0 P (f1ZAdjoint 0 Z_U) e q.1 q.2 :=
                g5d_f1ZProd_congr hOU0 m 0 (g5d_f1ZProd_one_left hF1 hP0) (fun _ _ _ => rfl) e q hq
        have h1 := hjU.2.2.2.2 m d P f hP hf
        have h2 := hjcU.1 _ _ h1
        have h3 := hjcU.2.2.2.2 m d (J_U (f1ZConj P)) (j_U (g5ModFormConj f)) hJP (hjU.2.1 d f hf)
        have h4 := hActU0.2.1 0 (f1ZAdjoint 0 Z_U) (f1ZAdjoint 0 Z_U) _ _ (fun _ _ _ => rfl)
          (fun r qt hqt => (h2 r qt hqt).trans (h3 r qt hqt))
        have h5 := hActU0.2.2.2.2.2.2.2.1 0 m d (f1ZAdjoint 0 Z_U) (J_cU (f1ZConj (J_U (f1ZConj P))))
          (j_cU (g5ModFormConj (j_U (g5ModFormConj f)))) hZUs.1 hJ2P (hjcU.2.1 d _ (hjU.2.1 d f hf))
        have h6 : f1ZEqOn U_U0 (f1ZProd 0 m (f1ZAdjoint 0 Z_U) (J_cU (f1ZConj (J_U (f1ZConj P)))))
            (f1ZProd m 0 P (f1ZAdjoint 0 Z_U)) :=
          fun e q hq => (g5d_f1ZProd_congr hOU0 0 m (fun _ _ _ => rfl) (hSq m P hP) e q hq).trans
            (hZ_inter e q hq)
        have h7 := hActU0.2.1 m _ _
          (j_cU (g5ModFormConj (j_U (g5ModFormConj f))))
          (j_cU (g5ModFormConj (j_U (g5ModFormConj f)))) h6 (fun _ _ _ => rfl)
        have h8 := hActU0.2.2.2.2.2.2.2.1 m 0 d P (f1ZAdjoint 0 Z_U)
          (j_cU (g5ModFormConj (j_U (g5ModFormConj f)))) hP0 hZUs.1 (hjcU.2.1 d _ (hjU.2.1 d f hf))
        intro r qt hqt
        have ha : g1Act 0 (f1ZAdjoint 0 Z_U) (g1Act m (J_cU (f1ZConj (J_U (f1ZConj P))))
            (j_cU (g5ModFormConj (j_U (g5ModFormConj f))))) r qt.1 qt.2 =
            g1Act (0 + m) (f1ZProd 0 m (f1ZAdjoint 0 Z_U) (J_cU (f1ZConj (J_U (f1ZConj P)))))
              (j_cU (g5ModFormConj (j_U (g5ModFormConj f)))) r qt.1 qt.2 := (h5 r qt hqt).symm
        have hb : g1Act (0 + m) (f1ZProd 0 m (f1ZAdjoint 0 Z_U) (J_cU (f1ZConj (J_U (f1ZConj P)))))
            (j_cU (g5ModFormConj (j_U (g5ModFormConj f)))) r qt.1 qt.2 =
            g1Act (m + 0) (f1ZProd m 0 P (f1ZAdjoint 0 Z_U))
              (j_cU (g5ModFormConj (j_U (g5ModFormConj f)))) r qt.1 qt.2 := by
          simpa [zero_add, add_zero] using h7 r qt hqt
        exact (h4 r qt hqt).trans (ha.trans (hb.trans (h8 r qt hqt)))
      -- Apply kernel Schur (T_g_3 Clause 3d.i) to T g1ModGen on W_U0
      have hGenU : g1ModIsAnalytic 0 W_U g1ModGen := (hG1.1.2.1 V_U hOV).1
      have hTzero : g1ModEqOn W_U0 (T g1ModZero) g1ModZero := by
        have hz : g1ModEqOn W_U g1ModZero (g1ModSmul 0 g1ModGen) := fun _ _ _ => by simp [g1ModZero, g1ModSmul]
        intro r qt hqt
        have h1 := hSemi _ _ hz r qt hqt
        have h2 := hSmul 0 0 g1ModGen hGenU r qt hqt
        exact h1.trans (h2.trans (by simp [g1ModSmul, g1ModZero]))
      have hP0_U : f1ZIsAnalytic 1 U_U g1OpP0 := g5d_f1ZIsAnalytic_mono hOU hCU (fun _ h => h.1) hG1.1.2.2.1
      have hDq_U : ∀ i : Fin 2, f1ZIsAnalytic 1 U_U (g1OpDq i) := fun i =>
        g5d_f1ZIsAnalytic_mono hOU hCU (fun _ h => h.1) (hG1.1.2.2.2.1 i)
      have hTgen_P0 : g1ModEqOn W_U0 (g1Act 1 g1OpP0 (T g1ModGen)) g1ModZero := fun r qt hqt =>
        ((hInter 1 0 g1OpP0 g1ModGen hP0_U hGenU r qt hqt).symm).trans
          ((hSemi _ _ (hG1.1.2.1 V_U hOV).2.1 r qt hqt).trans (hTzero r qt hqt))
      have hTgen_Dq : ∀ i : Fin 2, g1ModEqOn W_U0 (g1Act 1 (g1OpDq i) (T g1ModGen)) g1ModZero := fun i r qt hqt =>
        ((hInter 1 0 (g1OpDq i) g1ModGen (hDq_U i) hGenU r qt hqt).symm).trans
          ((hSemi _ _ ((hG1.1.2.1 V_U hOV).2.2.1 i) r qt hqt).trans (hTzero r qt hqt))
      obtain ⟨c, hc_eq⟩ := hG3.2.2.1.2.2.2.1 V_U0 (T g1ModGen) hOV0 hPV0 hNV0
        (hAna 0 g1ModGen hGenU) hTgen_P0 hTgen_Dq
      -- Determine c = s_cU * star s_U = 1 by evaluating T g1ModGen at pt₀ ∈ W_U0
      have hGen_cU : g1ModIsAnalytic 0 W_cU g1ModGen := (hG1.1.2.1 V_cU hOVc).1
      have hJU_gen_ana : g1ModIsAnalytic 0 W_cU (j_U (g5ModFormConj g1ModGen)) := hjU.2.1 0 g1ModGen hGenU
      have hDiv_cU := hG1.2.2.1 V_cU rZ_cU rTheta_cU 0 f1ZOne hOVc hrZc hrTc
        (g5d_f1ZIsAnalytic_one (g5d_g1Tube_open_conic hOVc hrZc hrTc).1
          (g5d_g1Tube_open_conic hOVc hrZc hrTc).2)
      obtain ⟨hP_ana, hP_act⟩ := hDiv_cU.2.2.2.2.2.2.1 (j_U (g5ModFormConj g1ModGen)) hJU_gen_ana
      set P := g1FormToSym 0 (j_U (g5ModFormConj g1ModGen))
      have hP_conj_ana := g5d_f1ZIsAnalytic_conj hP_ana
      have hJcU_P := hJcU.2.2.2.2.1 0 (f1ZConj P) hP_conj_ana
      have hpt0_U0 : (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) ∈ U_U0 := by
        refine ⟨by norm_num, ?_, by simp [hrZ0], by simp [hrT0], by simp [hrT0]⟩
        change ![pt₀.1 0, pt₀.1 1] ∈ V_U0
        have hqeq : (![pt₀.1 0, pt₀.1 1] : G1Q) = pt₀.1 := by funext i; fin_cases i <;> rfl
        rw [hqeq]; exact hpt0.1
      have hP_hom : f1IsHomog 0 (f1ConjPhaseSet U_cU) (f1Principal 0 (f1ZConj P)) :=
        fun q hq c hc => by simpa [f1Principal, f1Piece, f1ToDrop] using (hP_conj_ana.2.2.2.1 0).2 q hq c hc
      have hJP_val : J_cU (f1ZConj P) 0 ![0, pt₀.1 0, pt₀.1 1] ![1, 0, 0] = star s_U := by
        have h1 : f1Principal 0 (J_cU (f1ZConj P)) (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) =
            EJ_cU (f1Principal 0 (f1ZConj P)) (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) :=
          hJcU_P.2 (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) hpt0_U0
        have h2 := hEJ (f1Principal 0 (f1ZConj P)) hP_hom
        have h3 : f1Principal 0 (f1ZConj P) (![0, star (q_cU 0), star (q_cU 1)], ![1, 0, 0]) = star s_U := by
          change star (P 0 (conjVec ![0, star (q_cU 0), star (q_cU 1)]) (conjVec ![1, 0, 0])) = star s_U
          have hcv1 : conjVec ![0, star (q_cU 0), star (q_cU 1)] = ![0, q_cU 0, q_cU 1] := by
            funext i; fin_cases i <;> simp [conjVec]
          have hcv2 : conjVec ![1, 0, 0] = ![1, 0, 0] := by
            funext i; fin_cases i <;> simp [conjVec]
          rw [hcv1, hcv2]
          have hP0 : P 0 ![0, q_cU 0, q_cU 1] ![1, 0, 0] = j_U (g5ModFormConj g1ModGen) 0 q_cU 1 := by
            change g1FormToSym 0 (j_U (g5ModFormConj g1ModGen)) 0 ![0, q_cU 0, q_cU 1] ![1, 0, 0] = _
            have hqeq : (![q_cU 0, q_cU 1] : G1Q) = q_cU := by funext i; fin_cases i <;> rfl
            simp [g1FormToSym, f1OfDrop, hqeq]
          rw [hP0]; exact congrArg star hLead_U
        exact h1.trans (h2.trans h3)
      have hStep1 : j_cU (g5ModFormConj (j_U (g5ModFormConj g1ModGen))) 0 pt₀.1 pt₀.2 =
          g1Act 0 (J_cU (f1ZConj P)) (j_cU (g5ModFormConj g1ModGen)) 0 pt₀.1 pt₀.2 := by
        have h1 := hjcU.1 _ _ hP_act 0 pt₀ hpt0
        have h2 := hjcU.2.2.2.2 0 0 P g1ModGen hP_ana hGen_cU 0 pt₀ hpt0
        exact h1.symm.trans h2
      have hT_pt0 : T g1ModGen 0 pt₀.1 pt₀.2 = 1 := by
        change g1Act 0 (f1ZAdjoint 0 Z_U) (j_cU (g5ModFormConj (j_U (g5ModFormConj g1ModGen)))) 0 pt₀.1 pt₀.2 = 1
        rw [g5d_g1Act_deg0_zero, hZUs.2.1.2 _ hpt0_U0, one_mul, hStep1, g5d_g1Act_deg0_zero, hJP_val]
        change star s_U * g3LeadingCoeff (fun f => j_cU (g5ModFormConj f)) pt₀ = 1
        rw [hLead_cU, mul_comm, hs_prod]
      have hc1 : c = 1 := by
        have h := hc_eq 0 pt₀ hpt0
        rw [hT_pt0] at h
        change 1 = c * g1ModGen 0 pt₀.1 pt₀.2 at h
        simp [g1ModGen] at h
        exact h.symm
      have hTgen_eq : g1ModEqOn W_U0 (T g1ModGen) g1ModGen := fun r qt hqt => by
        have h := hc_eq r qt hqt
        rw [hc1] at h
        simpa [g1ModSmul] using h
      -- Deduce T m = m on W_U0 for any W_U-analytic m via Lemma G.1 analytic division on (U_U, W_U)
      intro d m hm
      have hZeroA : f1ZIsAnalytic d U_U f1ZZero :=
        ⟨fun _ _ _ _ => rfl, hOU, hCU,
          fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
          fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
      have hDiv_U := hG1.2.2.1 V_U rZ_U rTheta_U d f1ZZero hOV hrZ hrT hZeroA
      obtain ⟨hPm_ana, hPm_act⟩ := hDiv_U.2.2.2.2.2.2.1 m hm
      have hTm_eq : g1ModEqOn W_U0 (T m) m := fun r qt hqt => by
        have h1 := (hSemi _ _ hPm_act r qt hqt).symm
        have h2 := hInter d 0 (g1FormToSym d m) g1ModGen hPm_ana hGenU r qt hqt
        have h3 := hActU0.2.1 d (g1FormToSym d m) (g1FormToSym d m) (T g1ModGen) g1ModGen
          (fun _ _ _ => rfl) hTgen_eq r qt hqt
        have h4 := hPm_act r qt (hConeSub hqt)
        exact h1.trans (h2.trans (h3.trans h4))
      -- Multiply on the left by Z_U on (U_U0, W_U0)
      have hJm_ana : g1ModIsAnalytic d W_U0 (j_cU (g5ModFormConj (j_U (g5ModFormConj m)))) :=
        hjcU.2.1 d _ (hjU.2.1 d m hm)
      intro r qt hqt
      calc j_cU (g5ModFormConj (j_U (g5ModFormConj m))) r qt.1 qt.2
          = g1Act 0 f1ZOne (j_cU (g5ModFormConj (j_U (g5ModFormConj m)))) r qt.1 qt.2 :=
            (hActU0.2.2.1 d _ hJm_ana r qt hqt).symm
        _ = g1Act 0 (f1ZProd 0 0 Z_U (f1ZAdjoint 0 Z_U)) (j_cU (g5ModFormConj (j_U (g5ModFormConj m)))) r qt.1 qt.2 :=
            (hActU0.2.1 0 _ f1ZOne _ _ hZU.2.2.2 (fun _ _ _ => rfl) r qt hqt).symm
        _ = g1Act 0 Z_U (T m) r qt.1 qt.2 := by
            simpa [T, g3ActDeg0] using hActU0.2.2.2.2.2.2.2.1 0 0 d Z_U (f1ZAdjoint 0 Z_U) _ hZU.1 hZUs.1 hJm_ana r qt hqt
        _ = g3ActDeg0 Z_U m r qt.1 qt.2 :=
            hActU0.2.1 0 Z_U Z_U (T m) m (fun _ _ _ => rfl) hTm_eq r qt hqt
    · -- (4b) Strict scaling rejection on D_h_1_operator_domain_v2's IsOpRealStructureV2
      intro Λ ι O J_aff chartSwap JOp TOp ZOp jMod hO hReal s hs hScaled
      have hC := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hA_O := hC.1.1
      have hCbar := hT57.2.2.2.2.1 Λ ι (opToCalibratedAffine O) hC
      have hA_Obar := hCbar.1.1
      obtain ⟨W, hWnhds, _, hWAt, _, _, _, _, _, _, _, _, _, _, _, hConeNe, _⟩ :=
        hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h0W : (0 : MPt) ∈ W := mem_of_mem_nhds hWnhds
      have hCone0_ne : O.coneFrame 0 ≠ 0 := hConeNe 0 h0W
      have hAt0 := hWAt 0 h0W
      obtain ⟨i, q, q', hInBar, hyV, hMap, hDtgt⟩ := hReal.2.2.2.2.2.2.2.2.2.1
      have hEq1 := hReal.2.2.2.2.2.2.2.2.2.2 i q q' hInBar hyV hMap hDtgt
      have hEq2 := hScaled.2.2.2.2.2.2.2.2.2.2 i q q' hInBar hyV hMap hDtgt
      have hLHS : opModPrincipal 0
            (opModSmul s (jMod i (opModSmul ((conjOpTuple O).coneFrame 0 *
              (conjOpTuple O).skyFrame 0 i q) opModGen0))) q' 1 =
          s * opModPrincipal 0
            (jMod i (opModSmul ((conjOpTuple O).coneFrame 0 *
              (conjOpTuple O).skyFrame 0 i q) opModGen0)) q' 1 := rfl
      rw [hLHS, hEq1] at hEq2
      have hJbase0 : (conjCalibratedAffineHom J_aff).base 0 = 0 := hReal.1.2.1.2.1
      have hRHS_ne : ((conjCalibratedAffineHom J_aff).unit i (chartSwap i)
            (atlasCoord (conjOpTuple O).phiY
              ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q) i))⁻¹ *
          (O.coneFrame 0 * O.skyFrame 0 (chartSwap i) q') ≠ 0 := by
        have hIn_tgt : AtlasInChart O.OY
            ((conjCalibratedAffineHom J_aff).f (i, atlasCoord (conjOpTuple O).phiY
              ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q) i))
            (chartSwap i) := by
          obtain ⟨r, hpr, hrV, hfr⟩ := hMap
          have hp_same : AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY
              ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q)
              (i, atlasCoord (conjOpTuple O).phiY
                ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q) i) :=
            ⟨hInBar, rfl⟩
          have hSame_f : AtlasSame O.OY O.phiY
              ((conjCalibratedAffineHom J_aff).f (i, atlasCoord (conjOpTuple O).phiY
                ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q) i))
              (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q') :=
            g5d_atlasMapsTo_of_mem hA_Obar hA_O hReal.1.2.1.2.2.2.2.2.1 hyV
              ⟨r, g5d_atlasSame_trans hA_Obar (g5d_atlasSame_symm hA_Obar hp_same) hpr, hrV, hfr⟩
          have hInQ : AtlasInChart O.OY (O.Q 0 (O.modPatch (chartSwap i)).1 (O.modPatch (chartSwap i)).2 q')
              (chartSwap i) := by
            have h := hDtgt.1.2.1; rwa [hJbase0] at h
          exact (g5d_atlasSame_inChart hA_O hSame_f hInQ).1
        have hUnit_ne : (conjCalibratedAffineHom J_aff).unit i (chartSwap i)
            (atlasCoord (conjOpTuple O).phiY
              ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q) i) ≠ 0 :=
          (hReal.1.2.1.2.2.2.2.2.2.2.2.2.2.1 i _ (chartSwap i) hyV hIn_tgt).1
        have hModDom0 : (q', (1 : ℂ)) ∈ O.modDom 0 (chartSwap i) := by
          have h := hDtgt.1.1; rwa [hJbase0] at h
        have hSky_ne : O.skyFrame 0 (chartSwap i) q' ≠ 0 :=
          (hAt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (chartSwap i) (q', 1) hModDom0).2
        exact mul_ne_zero (inv_ne_zero hUnit_ne) (mul_ne_zero hCone0_ne hSky_ne)
      have hs1 : s = 1 := mul_right_cancel₀ hRHS_ne (hEq2.trans (one_mul _).symm)
      exact hs hs1
  · -- Clause (5): Concrete nontrivial Real-structure witness (Z_U = exp(1/p₀) ≠ 1, J_U = Ad(exp(1/(2p₀))))
    have ⟨hOs, hCs⟩ := g5d_conicSector_open_conic
    have hEhalf_alg := g5d_expInvP0_algebra (1 / 2 : ℂ) (1 / 2 : ℂ) (1 / 2 : ℂ)
    have hEhalf_unit : g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 (1 / 2)) := hEhalf_alg.2.2.2
    have hE1_unit : g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 1) :=
      (g5d_expInvP0_algebra 1 1 1).2.2.2
    have hEhalf_mul : f1ZEqOn f1ConicSector
        (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2))) (g5ExpInvP0 1) := by
      have h := hEhalf_alg.2.2.1
      rwa [show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num] at h
    have hEhalf_conj : f1ZConj (g5ExpInvP0 (1 / 2)) = g5ExpInvP0 (1 / 2) := by
      funext d y p
      unfold f1ZConj g5ExpInvP0
      split_ifs with hd
      · simp [conjVec, star_div₀]
      · simp
    have hE1_conj : f1ZConj (g5ExpInvP0 1) = g5ExpInvP0 1 := by
      funext d y p
      unfold f1ZConj g5ExpInvP0
      split_ifs with hd
      · simp [conjVec]
      · simp
    have hSectConj : f1ConjPhaseSet f1ConicSector = f1ConicSector := by
      ext q; simp [f1ConjPhaseSet, f1ConicSector, conjVec]
    -- Build J_U = linear extension of g5Ad (g5ExpInvP0 (1/2)) on both f1ConicSector and g1Tube Set.univ 1 1
    have ⟨hEhalf_s, hEhalf_ss⟩ := g5d_f1ZAdjoint_props hF1 hEhalf_unit
    have hExtAd : ∀ (U : Set F1PhasePt) (hOU : IsOpen U) (hCU : f1IsConic U) (hSub : U ⊆ f1ConicSector),
        ∃ k : F1ZSym → F1ZSym,
          (∀ P Q, f1ZEqOn U P Q → f1ZEqOn U (k P) (k Q)) ∧
          (∀ P Q, f1ZEqOn U (k (f1ZAdd P Q)) (f1ZAdd (k P) (k Q))) ∧
          (∀ c P, f1ZEqOn U (k (f1ZSmul c P)) (f1ZSmul c (k P))) ∧
          (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k P) (g5Ad (g5ExpInvP0 (1 / 2)) m P)) := by
      intro U hOU hCU hSub
      have hEh_U := g5d_f1ZIsAnalytic_mono hOU hCU hSub hEhalf_unit.1
      have hEhs_U := g5d_f1ZIsAnalytic_mono hOU hCU hSub hEhalf_s.1
      exact g5d_extend_analytic_op U hOU hCU
        (fun m P => g5Ad (g5ExpInvP0 (1 / 2)) m P)
        (fun m _ _ _ _ hPQ => g5d_f1ZProd_congr hOU m 0
          (g5d_f1ZProd_congr hOU 0 m (fun _ _ _ => rfl) hPQ) (fun _ _ _ => rfl))
        (fun m m' P hle hP => by
          have hEP_sh := (hF1.2.1 U 0 0 m m' (g5ExpInvP0 (1 / 2)) P (le_refl 0) hle hEh_U hP).1
          have hEP_A : f1ZIsAnalytic m U (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := by
            simpa using g5d_f1ZProd_analytic hF1 hEh_U hP
          have h1 := (hF1.2.1 U m m' 0 0 (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)
            (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) hle (le_refl 0) hEP_A hEhs_U).1
          intro d q hq
          exact (g5d_f1ZProd_congr hOU m' 0 hEP_sh (fun _ _ _ => rfl) d q hq).trans (h1 d q hq))
        (fun m s P1 P2 hP1 hP2 => by
          have hlin_prod_r : ∀ (m1 m2 : ℤ) (A B1 B2 : F1ZSym),
              f1ZIsAnalytic m1 U A → f1ZIsAnalytic m2 U B1 → f1ZIsAnalytic m2 U B2 →
              f1ZEqOn U (f1ZProd m1 m2 A (f1ZAdd B1 B2))
                (f1ZAdd (f1ZProd m1 m2 A B1) (f1ZProd m1 m2 A B2)) ∧
              f1ZEqOn U (f1ZProd m1 m2 A (f1ZSmul s B1))
                (f1ZSmul s (f1ZProd m1 m2 A B1)) := by
            intro m1 m2 A B1 B2 _ hB1 hB2
            constructor
            · intro d q hq
              simp only [f1ZAdd, f1ZProd, f1OfDrop]
              split_ifs with hd
              · unfold f1DropProd
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                unfold f1MultiSum
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a0 _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                have hY := g5d_f1IterY_add hOU (hB1.2.2.2.1 t).1 (hB2.2.2.2.1 t).1
                  ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
                change _ * f1IterY _ (fun z => f1Piece (f1ToDrop m2 B1) t z + f1Piece (f1ToDrop m2 B2) t z) q = _
                rw [hY]; ring
              · simp
            · intro d q hq
              simp only [f1ZSmul, f1ZProd, f1OfDrop]
              split_ifs with hd
              · unfold f1DropProd
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                unfold f1MultiSum
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a0 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                have hY := g5d_f1IterY_smul hOU s (hB1.2.2.2.1 t).1
                  ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
                change _ * f1IterY _ (fun z => s * f1Piece (f1ToDrop m2 B1) t z) q = _
                rw [hY]; ring
              · simp
          have hlin_prod_l : ∀ (m1 m2 : ℤ) (A1 A2 B : F1ZSym),
              f1ZIsAnalytic m1 U A1 → f1ZIsAnalytic m1 U A2 → f1ZIsAnalytic m2 U B →
              f1ZEqOn U (f1ZProd m1 m2 (f1ZAdd A1 A2) B)
                (f1ZAdd (f1ZProd m1 m2 A1 B) (f1ZProd m1 m2 A2 B)) ∧
              f1ZEqOn U (f1ZProd m1 m2 (f1ZSmul s A1) B)
                (f1ZSmul s (f1ZProd m1 m2 A1 B)) := by
            intro m1 m2 A1 A2 B hA1 hA2 _
            constructor
            · intro d q hq
              simp only [f1ZAdd, f1ZProd, f1OfDrop]
              split_ifs with hd
              · unfold f1DropProd
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                unfold f1MultiSum
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a0 _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                have hP := g5d_f1IterP_add hOU (hA1.2.2.2.1 r).1 (hA2.2.2.2.1 r).1
                  ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
                change _ * f1IterP _ (fun z => f1Piece (f1ToDrop m1 A1) r z + f1Piece (f1ToDrop m1 A2) r z) q * _ = _
                rw [hP]; ring
              · simp
            · intro d q hq
              simp only [f1ZSmul, f1ZProd, f1OfDrop]
              split_ifs with hd
              · unfold f1DropProd
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                unfold f1MultiSum
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a0 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                have hP := g5d_f1IterP_smul hOU s (hA1.2.2.2.1 r).1
                  ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
                change _ * f1IterP _ (fun z => s * f1Piece (f1ToDrop m1 A1) r z) q * _ = _
                rw [hP]; ring
              · simp
          have hEP1 : f1ZIsAnalytic m U (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P1) := by
            simpa using g5d_f1ZProd_analytic hF1 hEh_U hP1
          have hEP2 : f1ZIsAnalytic m U (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P2) := by
            simpa using g5d_f1ZProd_analytic hF1 hEh_U hP2
          constructor
          · intro d q hq
            exact (g5d_f1ZProd_congr hOU m 0 (hlin_prod_r 0 m _ P1 P2 hEh_U hP1 hP2).1
              (fun _ _ _ => rfl) d q hq).trans ((hlin_prod_l m 0 _ _ _ hEP1 hEP2 hEhs_U).1 d q hq)
          · intro d q hq
            exact (g5d_f1ZProd_congr hOU m 0 (hlin_prod_r 0 m _ P1 P2 hEh_U hP1 hP2).2
              (fun _ _ _ => rfl) d q hq).trans ((hlin_prod_l m 0 _ _ _ hEP1 hEP2 hEhs_U).2 d q hq))
    have ⟨hOTube, hCTube⟩ := g5d_g1Tube_open_conic isOpen_univ zero_lt_one zero_lt_one
    have hSubTube : g1Tube Set.univ 1 1 ⊆ f1ConicSector := fun _ h => h.1
    obtain ⟨k1, hk1_cong, hk1_add, hk1_smul, hk1_ana⟩ := hExtAd f1ConicSector hOs hCs (Set.Subset.refl _)
    obtain ⟨k2, hk2_cong, hk2_add, hk2_smul, hk2_ana⟩ := hExtAd (g1Tube Set.univ 1 1) hOTube hCTube hSubTube
    classical
    let J_U : F1ZSym → F1ZSym := fun P d y p =>
      if (y, p) ∈ g1Tube Set.univ 1 1 then k2 P d y p else k1 P d y p
    have hJ_cong : ∀ P Q, f1ZEqOn f1ConicSector P Q → f1ZEqOn f1ConicSector (J_U P) (J_U Q) := by
      intro P Q hPQ d q hq
      change (if q ∈ g1Tube Set.univ 1 1 then k2 P d q.1 q.2 else k1 P d q.1 q.2) =
        (if q ∈ g1Tube Set.univ 1 1 then k2 Q d q.1 q.2 else k1 Q d q.1 q.2)
      split_ifs with hqt
      · exact hk2_cong P Q (fun e z hz => hPQ e z (hSubTube hz)) d q hqt
      · exact hk1_cong P Q hPQ d q hq
    have hJ_add : ∀ P Q, f1ZEqOn f1ConicSector (J_U (f1ZAdd P Q)) (f1ZAdd (J_U P) (J_U Q)) := by
      intro P Q d q hq
      change (if q ∈ g1Tube Set.univ 1 1 then k2 (f1ZAdd P Q) d q.1 q.2 else k1 (f1ZAdd P Q) d q.1 q.2) =
        (if q ∈ g1Tube Set.univ 1 1 then k2 P d q.1 q.2 else k1 P d q.1 q.2) +
        (if q ∈ g1Tube Set.univ 1 1 then k2 Q d q.1 q.2 else k1 Q d q.1 q.2)
      split_ifs with hqt
      · exact hk2_add P Q d q hqt
      · exact hk1_add P Q d q hq
    have hJ_smul : ∀ c P, f1ZEqOn f1ConicSector (J_U (f1ZSmul c P)) (f1ZSmul c (J_U P)) := by
      intro c P d q hq
      change (if q ∈ g1Tube Set.univ 1 1 then k2 (f1ZSmul c P) d q.1 q.2 else k1 (f1ZSmul c P) d q.1 q.2) =
        c * (if q ∈ g1Tube Set.univ 1 1 then k2 P d q.1 q.2 else k1 P d q.1 q.2)
      split_ifs with hqt
      · exact hk2_smul c P d q hqt
      · exact hk1_smul c P d q hq
    have hJ_ana : ∀ m P, f1ZIsAnalytic m f1ConicSector P →
        f1ZEqOn f1ConicSector (J_U P) (g5Ad (g5ExpInvP0 (1 / 2)) m P) := by
      intro m P hP d q hq
      change (if q ∈ g1Tube Set.univ 1 1 then k2 P d q.1 q.2 else k1 P d q.1 q.2) = _
      split_ifs with hqt
      · exact hk2_ana m P (g5d_f1ZIsAnalytic_mono hOTube hCTube hSubTube hP) d q hqt
      · exact hk1_ana m P hP d q hq
    have hJ_ana_tube : ∀ m P, f1ZIsAnalytic m (g1Tube Set.univ 1 1) P →
        f1ZEqOn (g1Tube Set.univ 1 1) (J_U P) (g5Ad (g5ExpInvP0 (1 / 2)) m P) := by
      intro m P hP d q hqt
      change (if q ∈ g1Tube Set.univ 1 1 then k2 P d q.1 q.2 else k1 P d q.1 q.2) = _
      simp only [hqt, ↓reduceIte]
      exact hk2_ana m P hP d q hqt
    have hJU_loc : f1IsLocalOpMap f1ConicSector f1ConicSector J_U id := by
      refine ⟨hJ_cong, ?_, hJ_add, hJ_smul, ?_, ?_, ?_⟩
      · intro d q hq
        have h1A := g5d_f1ZIsAnalytic_one hOs hCs
        exact (hJ_ana 0 f1ZOne h1A d q hq).trans
          ((g5d_f1ZProd_congr hOs 0 0 (g5d_f1ZProd_one_right hF1 hEhalf_unit.1) (fun _ _ _ => rfl) d q hq).trans
            (hEhalf_unit.2.2.2 d q hq))
      · intro m P hP
        have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := by
          simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hP
        have hAdA : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 (1 / 2)) m P) := by
          simpa [g5Ad] using g5d_f1ZProd_analytic hF1 hEP hEhalf_s.1
        have hEq := hJ_ana m P hP
        refine ⟨g5d_f1ZIsAnalytic_of_eqOn hAdA (fun d q hq => (hEq d q hq).symm), fun q hq => ?_⟩
        unfold f1Principal id
        rw [hEq m q hq]
        have he1 := hEhalf_unit.2.1.2 q hq
        have hes1 := hEhalf_s.2.1.2 q hq
        simp only [one_div] at he1 hes1
        simp [g5Ad, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
          f1Piece, f1ToDrop, he1, hes1]
      · intro m n P Q hP hQ d q hq
        have hPQ := g5d_f1ZProd_analytic hF1 hP hQ
        have hEqP := hJ_ana m P hP
        have hEqQ := hJ_ana n Q hQ
        have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := by
          simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hP
        have hEQ : f1ZIsAnalytic n f1ConicSector (f1ZProd 0 n (g5ExpInvP0 (1 / 2)) Q) := by
          simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hQ
        have hAdQ : f1ZIsAnalytic n f1ConicSector (g5Ad (g5ExpInvP0 (1 / 2)) n Q) := by
          simpa [g5Ad] using g5d_f1ZProd_analytic hF1 hEQ hEhalf_s.1
        rw [hJ_ana (m + n) (f1ZProd m n P Q) hPQ d q hq]
        calc g5Ad (g5ExpInvP0 (1 / 2)) (m + n) (f1ZProd m n P Q) d q.1 q.2
            = f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) Q)
                (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs (m + n) 0 (fun e z hz => by
                simpa using (g5d_f1ZProd_assoc hF1 hEhalf_unit.1 hP hQ e z hz).symm) (fun _ _ _ => rfl) d q hq
          _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)
                (f1ZProd n 0 Q (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 := by
              simpa using g5d_f1ZProd_assoc hF1 hEP hQ hEhalf_s.1 d q hq
          _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)
                (f1ZProd n 0 (f1ZProd 0 n f1ZOne Q) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m n (fun _ _ _ => rfl)
                (g5d_f1ZProd_congr hOs n 0 (fun e z hz => (g5d_f1ZProd_one_left hF1 hQ e z hz).symm)
                  (fun _ _ _ => rfl)) d q hq
          _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)
                (f1ZProd n 0 (f1ZProd 0 n (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) (g5ExpInvP0 (1 / 2))) Q)
                  (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m n (fun _ _ _ => rfl)
                (g5d_f1ZProd_congr hOs n 0
                  (g5d_f1ZProd_congr hOs 0 n (fun e z hz => (hEhalf_unit.2.2.1 e z hz).symm)
                    (fun _ _ _ => rfl)) (fun _ _ _ => rfl)) d q hq
          _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)
                (f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))
                  (f1ZProd 0 n (g5ExpInvP0 (1 / 2)) Q)) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m n (fun _ _ _ => rfl)
                (g5d_f1ZProd_congr hOs n 0
                  (fun e z hz => by simpa using g5d_f1ZProd_assoc hF1 hEhalf_s.1 hEhalf_unit.1 hQ e z hz)
                  (fun _ _ _ => rfl)) d q hq
          _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)
                (f1ZProd 0 n (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) (g5Ad (g5ExpInvP0 (1 / 2)) n Q)) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m n (fun _ _ _ => rfl)
                (fun e z hz => by simpa [g5Ad] using g5d_f1ZProd_assoc hF1 hEhalf_s.1 hEQ hEhalf_s.1 e z hz) d q hq
          _ = f1ZProd m n (g5Ad (g5ExpInvP0 (1 / 2)) m P) (g5Ad (g5ExpInvP0 (1 / 2)) n Q) d q.1 q.2 := by
              simpa [g5Ad] using (g5d_f1ZProd_assoc hF1 hEP hEhalf_s.1 hAdQ d q hq).symm
          _ = f1ZProd m n (J_U P) (J_U Q) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m n (fun e z hz => (hEqP e z hz).symm)
                (fun e z hz => (hEqQ e z hz).symm) d q hq
      · intro m P hP d q hq
        have hPs := g5d_f1ZAdjoint_analytic hF1 hP
        have hEqP := hJ_ana m P hP
        have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := by
          simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hP
        rw [hJ_ana m (f1ZAdjoint m P) hPs d q hq]
        calc g5Ad (g5ExpInvP0 (1 / 2)) m (f1ZAdjoint m P) d q.1 q.2
            = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) (f1ZAdjoint m P))
                (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m 0
                (g5d_f1ZProd_congr hOs 0 m (fun e z hz => (hEhalf_ss e z hz).symm) (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) d q hq
          _ = f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))))
                (f1ZProd m 0 (f1ZAdjoint m P) (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 := by
              simpa using g5d_f1ZProd_assoc hF1 (g5d_f1ZAdjoint_analytic hF1 hEhalf_s.1) hPs hEhalf_s.1 d q hq
          _ = f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))))
                (f1ZAdjoint m (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P)) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs 0 m (fun _ _ _ => rfl)
                (fun e z hz => by simpa using (g5d_f1ZAdjoint_prod hF1 hEhalf_unit.1 hP e z hz).symm) d q hq
          _ = f1ZAdjoint m (g5Ad (g5ExpInvP0 (1 / 2)) m P) d q.1 q.2 := by
              simpa [g5Ad] using (g5d_f1ZAdjoint_prod hF1 hEP hEhalf_s.1 d q hq).symm
          _ = f1ZAdjoint m (J_U P) d q.1 q.2 :=
              g5d_f1ZAdjoint_congr hOs hCs m (fun e z hz => (hEqP e z hz).symm) d q hq
    let j_U : G1ModForm → G1ModForm := g3ActDeg0 (g5ExpInvP0 (1 / 2))
    let EJ_U : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun g q => g (g5dSwapPhase q)
    let J_sw : F1ZSym → F1ZSym := fun P => J_U (g5dSwapSym P)
    have hSectSwap : ∀ q ∈ f1ConicSector, g5dSwapPhase q ∈ f1ConicSector := fun _ hq => hq
    have hSwapLoc : f1IsLocalOpMap f1ConicSector f1ConicSector g5dSwapSym EJ_U :=
      g5d_swapSym_localOpMap hSectSwap
    have hJsw_loc : f1IsLocalOpMap f1ConicSector f1ConicSector J_sw EJ_U := by
      refine ⟨fun _ _ hPQ => hJU_loc.1 _ _ (hSwapLoc.1 _ _ hPQ),
        fun d q hq => (hJU_loc.1 _ _ hSwapLoc.2.1 d q hq).trans (hJU_loc.2.1 d q hq),
        fun P Q d q hq => (hJU_loc.1 _ _ (hSwapLoc.2.2.1 P Q) d q hq).trans (hJU_loc.2.2.1 _ _ d q hq),
        fun c P d q hq => (hJU_loc.1 _ _ (hSwapLoc.2.2.2.1 c P) d q hq).trans (hJU_loc.2.2.2.1 c _ d q hq),
        fun m P hP => ⟨(hJU_loc.2.2.2.2.1 m _ (hSwapLoc.2.2.2.2.1 m P hP).1).1, fun q hq =>
          ((hJU_loc.2.2.2.2.1 m _ (hSwapLoc.2.2.2.2.1 m P hP).1).2 q hq).trans
            ((hSwapLoc.2.2.2.2.1 m P hP).2 q hq)⟩,
        fun m n P Q hP hQ d q hq =>
          (hJU_loc.1 _ _ (hSwapLoc.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
            (hJU_loc.2.2.2.2.2.1 m n _ _ (hSwapLoc.2.2.2.2.1 m P hP).1 (hSwapLoc.2.2.2.2.1 n Q hQ).1 d q hq),
        fun m P hP d q hq =>
          (hJU_loc.1 _ _ (hSwapLoc.2.2.2.2.2.2 m P hP) d q hq).trans
            (hJU_loc.2.2.2.2.2.2 m _ (hSwapLoc.2.2.2.2.1 m P hP).1 d q hq)⟩
    have hSwap_exp : ∀ c : ℂ, g5dSwapSym (g5ExpInvP0 c) = g5ExpInvP0 c := fun c => by
      funext d y p; unfold g5dSwapSym g5ExpInvP0; split_ifs <;> rfl
    have hSwap_conj : ∀ P : F1ZSym, g5dSwapSym (f1ZConj P) = f1ZConj (g5dSwapSym P) := fun P => by
      funext d y p
      unfold g5dSwapSym f1ZConj
      dsimp only
      have hy : conjVec (![y 0, y 2, y 1] : F1Coord) = ![conjVec y 0, conjVec y 2, conjVec y 1] := by
        funext i; fin_cases i <;> simp [conjVec]
      have hp : conjVec (![p 0, p 2, p 1] : F1Coord) = ![conjVec p 0, conjVec p 2, conjVec p 1] := by
        funext i; fin_cases i <;> simp [conjVec]
      rw [hy, hp]
    have hSwap_invol : ∀ P : F1ZSym, g5dSwapSym (g5dSwapSym P) = P := fun P => by
      funext d y p
      unfold g5dSwapSym
      have hy : (![(![y 0, y 2, y 1] : F1Coord) 0, (![y 0, y 2, y 1] : F1Coord) 2,
          (![y 0, y 2, y 1] : F1Coord) 1] : F1Coord) = y := by funext i; fin_cases i <;> rfl
      have hp : (![(![p 0, p 2, p 1] : F1Coord) 0, (![p 0, p 2, p 1] : F1Coord) 2,
          (![p 0, p 2, p 1] : F1Coord) 1] : F1Coord) = p := by funext i; fin_cases i <;> rfl
      rw [hy, hp]
    refine ⟨J_sw, J_sw, EJ_U, EJ_U, g5ExpInvP0 1, g5ExpInvP0 1, j_U, j_U, hJsw_loc, hJsw_loc, ?_, ?_, ?_, ?_, ?_⟩
    · -- g5SatisfiesRealSquare for ruling-swapped J_sw
      refine ⟨hE1_unit, hE1_unit, fun m P hP => ?_, ?_⟩
      · have hPconj : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by
          rw [← hSectConj]; exact g5d_f1ZIsAnalytic_conj hP
        have hPsw_conj : f1ZIsAnalytic m f1ConicSector (g5dSwapSym (f1ZConj P)) :=
          g5d_swapSym_analytic hSectSwap hPconj
        have hJP_eq : f1ZEqOn f1ConicSector (J_sw (f1ZConj P))
            (g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym (f1ZConj P))) :=
          hJ_ana m _ hPsw_conj
        have hEPc : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym (f1ZConj P))) := by
          simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hPsw_conj
        have hConj_JP : f1ZEqOn f1ConicSector (f1ZConj (J_sw (f1ZConj P)))
            (g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym P)) := by
          intro d q hq
          have hq' : g5ConjPhasePt q ∈ f1ConicSector := by
            change q ∈ f1ConjPhaseSet f1ConicSector; rwa [hSectConj]
          have h1 : f1ZConj (J_sw (f1ZConj P)) d q.1 q.2 =
              f1ZConj (g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym (f1ZConj P))) d q.1 q.2 := by
            change star (J_sw (f1ZConj P) d (conjVec q.1) (conjVec q.2)) = _
            rw [hJP_eq d (conjVec q.1, conjVec q.2) hq']; rfl
          have h2 : f1ZConj (g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym (f1ZConj P))) d q.1 q.2 =
              f1ZProd m 0 (f1ZConj (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym (f1ZConj P))))
                (f1ZConj (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 :=
            g5d_f1ZConj_prod hEPc hEhalf_s.1 d q (by rwa [hSectConj])
          have hPcc : f1ZConj (g5dSwapSym (f1ZConj P)) = g5dSwapSym P := by
            rw [hSwap_conj]; funext e y p; simp [f1ZConj, g5d_conjVec_invol]
          have h3 : f1ZProd m 0 (f1ZConj (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym (f1ZConj P))))
                (f1ZConj (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 =
              g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym P) d q.1 q.2 := by
            have hL : f1ZEqOn f1ConicSector
                (f1ZConj (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym (f1ZConj P))))
                (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym P)) := by
              intro e z hz
              have h := g5d_f1ZConj_prod hEhalf_unit.1 hPsw_conj e z (by rwa [hSectConj])
              rwa [hEhalf_conj, hPcc] at h
            have hR : f1ZEqOn f1ConicSector (f1ZConj (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))))
                (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) := by
              intro e z hz
              have h := g5d_f1ZConj_adjoint hEhalf_unit.1 e z (by rwa [hSectConj])
              rwa [hEhalf_conj] at h
            exact g5d_f1ZProd_congr hOs m 0 hL hR d q hq
          exact h1.trans (h2.trans h3)
        have hSwap_Conj_JP : f1ZEqOn f1ConicSector (g5dSwapSym (f1ZConj (J_sw (f1ZConj P))))
            (g5Ad (g5ExpInvP0 (1 / 2)) m P) := by
          have hPsw_ana := g5d_swapSym_analytic hSectSwap hP
          have hEPsw : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym P)) := by
            simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hPsw_ana
          intro d q hq
          have h1 : g5dSwapSym (f1ZConj (J_sw (f1ZConj P))) d q.1 q.2 =
              g5dSwapSym (g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym P)) d q.1 q.2 :=
            hConj_JP d (g5dSwapPhase q) (hSectSwap q hq)
          have h2 : g5dSwapSym (g5Ad (g5ExpInvP0 (1 / 2)) m (g5dSwapSym P)) d q.1 q.2 =
              f1ZProd m 0 (g5dSwapSym (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym P)))
                (g5dSwapSym (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2)))) d q.1 q.2 :=
            hSwapLoc.2.2.2.2.2.1 m 0 _ _ hEPsw hEhalf_s.1 d q hq
          have hL : f1ZEqOn f1ConicSector (g5dSwapSym (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) (g5dSwapSym P)))
              (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) P) := by
            intro e z hz
            have h := hSwapLoc.2.2.2.2.2.1 0 m _ _ hEhalf_unit.1 hPsw_ana e z hz
            rwa [hSwap_exp, hSwap_invol] at h
          have hR : f1ZEqOn f1ConicSector (g5dSwapSym (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))))
              (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) := by
            intro e z hz
            have h := hSwapLoc.2.2.2.2.2.2 0 _ hEhalf_unit.1 e z hz
            rwa [hSwap_exp] at h
          exact h1.trans (h2.trans (g5d_f1ZProd_congr hOs m 0 hL hR d q hq))
        have hAd1_ana : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 (1 / 2)) m P) := by
          simpa [g5Ad] using g5d_f1ZProd_analytic hF1
            (by simpa using g5d_f1ZProd_analytic hF1 hEhalf_unit.1 hP) hEhalf_s.1
        have hE1s : f1ZEqOn f1ConicSector
            (f1ZAdjoint 0 (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2))))
            (f1ZAdjoint 0 (g5ExpInvP0 1)) :=
          g5d_f1ZAdjoint_congr hOs hCs 0 hEhalf_mul
        intro d q hq
        calc J_sw (f1ZConj (J_sw (f1ZConj P))) d q.1 q.2
            = J_U (g5Ad (g5ExpInvP0 (1 / 2)) m P) d q.1 q.2 := hJ_cong _ _ hSwap_Conj_JP d q hq
          _ = g5Ad (g5ExpInvP0 (1 / 2)) m (g5Ad (g5ExpInvP0 (1 / 2)) m P) d q.1 q.2 :=
              hJ_ana m _ hAd1_ana d q hq
          _ = g5Ad (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2))) m P d q.1 q.2 :=
              g5d_ad_comp hF1 hEhalf_unit hEhalf_unit hP d q hq
          _ = g5Ad (g5ExpInvP0 1) m P d q.1 q.2 :=
              g5d_f1ZProd_congr hOs m 0 (g5d_f1ZProd_congr hOs 0 m hEhalf_mul (fun _ _ _ => rfl))
                hE1s d q hq
      · -- J_sw (f1ZConj (g5ExpInvP0 1)) = g5ExpInvP0 1 on f1ConicSector
        change f1ZEqOn f1ConicSector (J_U (g5dSwapSym (f1ZConj (g5ExpInvP0 1)))) (g5ExpInvP0 1)
        rw [hE1_conj, hSwap_exp]
        have hHalf1 := (g5d_expInvP0_algebra (1 / 2) (1 / 2) 1).2.2.1
        have hHalf2 := (g5d_expInvP0_algebra (1 / 2) (1 / 2 + 1) (-(1 / 2))).2.2.1
        have hHalfAdj := (g5d_expInvP0_algebra (1 / 2) (1 / 2) (1 / 2)).2.1
        intro d q hq
        calc J_U (g5ExpInvP0 1) d q.1 q.2
            = g5Ad (g5ExpInvP0 (1 / 2)) 0 (g5ExpInvP0 1) d q.1 q.2 := hJ_ana 0 _ hE1_unit.1 d q hq
          _ = f1ZProd 0 0 (g5ExpInvP0 (1 / 2 + 1)) (g5ExpInvP0 (-(1 / 2))) d q.1 q.2 :=
              g5d_f1ZProd_congr hOs 0 0 hHalf1 hHalfAdj d q hq
          _ = g5ExpInvP0 (1 / 2 + 1 + -(1 / 2)) d q.1 q.2 := hHalf2 d q hq
          _ = g5ExpInvP0 1 d q.1 q.2 := by rw [show (1 / 2 : ℂ) + 1 + -(1 / 2) = 1 by ring]
    · -- g5SatisfiesRealModSquare on g1ConeDom Set.univ
      have hActUniv := hG1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
      have ⟨hOU, hCU⟩ := g5d_g1Tube_open_conic isOpen_univ zero_lt_one zero_lt_one
      have hSubSect : g1Tube Set.univ 1 1 ⊆ f1ConicSector := fun _ h => h.1
      have hEhalf_tube := g5d_f1ZIsAnalytic_mono hOU hCU hSubSect hEhalf_unit.1
      have hConj_comm : ∀ f : G1ModForm, g5ModFormConj (j_U (g5ModFormConj f)) = j_U f := by
        intro f; funext r q t
        unfold g5ModFormConj j_U g3ActDeg0
        rw [g5d_expInvP0_g1Act (1 / 2), g5d_expInvP0_g1Act (1 / 2), star_sum]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        have hqeq : (![star ((![star (q 1), star (q 0)] : G1Q) 1),
            star ((![star (q 1), star (q 0)] : G1Q) 0)] : G1Q) = q := by
          funext i; fin_cases i <;> simp
        simp only [star_mul', star_inv₀, star_natCast, star_pow, star_div₀, star_one, star_ofNat,
          star_zpow₀, star_star, hqeq]
      intro d m hm r qt hqt
      rw [hConj_comm m]
      calc j_U (j_U m) r qt.1 qt.2
          = g1Act 0 (f1ZProd 0 0 (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2))) m r qt.1 qt.2 := by
            simpa [j_U, g3ActDeg0] using
              (hActUniv.2.2.2.2.2.2.2.1 0 0 d (g5ExpInvP0 (1 / 2)) (g5ExpInvP0 (1 / 2)) m
                hEhalf_tube hEhalf_tube hm r qt hqt).symm
        _ = g3ActDeg0 (g5ExpInvP0 1) m r qt.1 qt.2 :=
            hActUniv.2.1 0 _ _ m m (fun e z hz => hEhalf_mul e z (hSubSect hz)) (fun _ _ _ => rfl) r qt hqt
    · -- Genuine antilinear semilinearity linking (j_U ∘ g5ModFormConj) to (J_sw ∘ f1ZConj)
      have hActUniv := hG1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
      have ⟨hOU, hCU⟩ := g5d_g1Tube_open_conic isOpen_univ zero_lt_one zero_lt_one
      have hSubSect : g1Tube Set.univ 1 1 ⊆ f1ConicSector := fun _ h => h.1
      have hEhalf_tube := g5d_f1ZIsAnalytic_mono hOU hCU hSubSect hEhalf_unit.1
      have hEhalf_s_tube := g5d_f1ZIsAnalytic_mono hOU hCU hSubSect hEhalf_s.1
      have hTubeConjEq : f1ConjPhaseSet (g1Tube Set.univ 1 1) = g1Tube Set.univ 1 1 := by
        ext z; constructor
        · intro hz
          refine ⟨by simpa [g5ConjPhasePt, conjVec] using star_ne_zero.mpr hz.1, Set.mem_univ _,
            by simpa [g5ConjPhasePt, conjVec, norm_star] using hz.2.2.1,
            by simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.1,
            by simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.2⟩
        · intro hz
          refine ⟨star_ne_zero.mpr hz.1, Set.mem_univ _,
            by simpa [g5ConjPhasePt, conjVec, norm_star] using hz.2.2.1,
            by simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.1,
            by simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.2⟩
      have hTubeSwap : ∀ z ∈ g1Tube Set.univ 1 1, g5dSwapPhase z ∈ g1Tube Set.univ 1 1 := fun _ hz =>
        ⟨hz.1, Set.mem_univ _, hz.2.2.1, hz.2.2.2.2, hz.2.2.2.1⟩
      have hSemiAct : ∀ m d P f, f1ZIsAnalytic m (g1Tube Set.univ 1 1) P →
          g1ModIsAnalytic d (g1ConeDom Set.univ) f →
          g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1Act m P f)))
            (g1Act m (J_sw (f1ZConj P)) (j_U (g5ModFormConj f))) := by
        intro m d P f hP hf
        set Q := g5dSwapSym (f1ZConj P)
        have hPconj : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZConj P) := by
          rw [← hTubeConjEq]; exact g5d_f1ZIsAnalytic_conj hP
        have hQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) Q := g5d_swapSym_analytic hTubeSwap hPconj
        have hfc : g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := g5d_modFormConj_analytic hf
        have hJQ_eq : f1ZEqOn (g1Tube Set.univ 1 1) (J_sw (f1ZConj P))
            (g5Ad (g5ExpInvP0 (1 / 2)) m Q) := hJ_ana_tube m Q hQ_tube
        have hEQ : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) := by
          simpa using g5d_f1ZProd_analytic hF1 hEhalf_tube hQ_tube
        have hAdQ : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (g5Ad (g5ExpInvP0 (1 / 2)) m Q) := by
          simpa [g5Ad] using g5d_f1ZProd_analytic hF1 hEQ hEhalf_s_tube
        have hJQ_ana : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (J_sw (f1ZConj P)) :=
          g5d_f1ZIsAnalytic_of_eqOn hAdQ (fun e z hz => (hJQ_eq e z hz).symm)
        have hProdEq : f1ZEqOn (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q)
            (f1ZProd m 0 (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2))) := by
          intro e z hz
          calc f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q e z.1 z.2
              = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) f1ZOne e z.1 z.2 :=
                (g5d_f1ZProd_one_right hF1 hEQ e z hz).symm
            _ = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q)
                  (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 (1 / 2))) (g5ExpInvP0 (1 / 2))) e z.1 z.2 :=
                g5d_f1ZProd_congr hOU m 0 (fun _ _ _ => rfl)
                  (fun e' w hw => (hEhalf_unit.2.2.1 e' w (hSubSect hw)).symm) e z hz
            _ = f1ZProd m 0 (g5Ad (g5ExpInvP0 (1 / 2)) m Q) (g5ExpInvP0 (1 / 2)) e z.1 z.2 := by
                simpa [g5Ad] using (g5d_f1ZProd_assoc hF1 hEQ hEhalf_s_tube hEhalf_tube e z hz).symm
            _ = f1ZProd m 0 (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2)) e z.1 z.2 :=
                g5d_f1ZProd_congr hOU m 0 (fun e' w hw => (hJQ_eq e' w hw).symm)
                  (fun _ _ _ => rfl) e z hz
        intro r qt hqt
        have hL1 : j_U (g5ModFormConj (g1Act m P f)) r qt.1 qt.2 =
            g1Act 0 (g5ExpInvP0 (1 / 2)) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 :=
          hActUniv.2.1 0 _ _ _ _ (fun _ _ _ => rfl) (g5d_modFormConj_g1Act hG1 hP hf) r qt hqt
        have hL2 : g1Act 0 (g5ExpInvP0 (1 / 2)) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 =
            g1Act m (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) (g5ModFormConj f) r qt.1 qt.2 := by
          simpa [zero_add] using
            (hActUniv.2.2.2.2.2.2.2.1 0 m d (g5ExpInvP0 (1 / 2)) Q (g5ModFormConj f)
              hEhalf_tube hQ_tube hfc r qt hqt).symm
        have hL3 : g1Act m (f1ZProd 0 m (g5ExpInvP0 (1 / 2)) Q) (g5ModFormConj f) r qt.1 qt.2 =
            g1Act m (f1ZProd m 0 (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2))) (g5ModFormConj f) r qt.1 qt.2 :=
          hActUniv.2.1 m _ _ _ _ hProdEq (fun _ _ _ => rfl) r qt hqt
        have hL4 : g1Act m (f1ZProd m 0 (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2))) (g5ModFormConj f) r qt.1 qt.2 =
            g1Act m (J_sw (f1ZConj P)) (j_U (g5ModFormConj f)) r qt.1 qt.2 := by
          simpa [add_zero, j_U, g3ActDeg0] using
            hActUniv.2.2.2.2.2.2.2.1 m 0 d (J_sw (f1ZConj P)) (g5ExpInvP0 (1 / 2)) (g5ModFormConj f)
              hJQ_ana hEhalf_tube hfc r qt hqt
        exact hL1.trans (hL2.trans (hL3.trans hL4))
      refine ⟨fun f g hfg => hActUniv.2.1 0 _ _ _ _ (fun _ _ _ => rfl) (fun r qt hqt => by
          change star (f r (g5dConjModPt qt).1 (g5dConjModPt qt).2) = star (g r (g5dConjModPt qt).1 (g5dConjModPt qt).2)
          exact congrArg star (hfg r (g5dConjModPt qt) ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩)),
        fun d f hf => by simpa [j_U, g3ActDeg0] using hActUniv.1 0 d _ _ hEhalf_tube (g5d_modFormConj_analytic hf),
        fun d f g hf hg => by
          have hadd : g5ModFormConj (g1ModAdd f g) = g1ModAdd (g5ModFormConj f) (g5ModFormConj g) := by
            funext r q t; simp [g5ModFormConj, g1ModAdd]
          rw [hadd]
          exact hActUniv.2.2.2.2.2.1 0 d _ _ _ hEhalf_tube (g5d_modFormConj_analytic hf) (g5d_modFormConj_analytic hg),
        fun d c f hf => by
          have hsm : g5ModFormConj (g1ModSmul c f) = g1ModSmul (star c) (g5ModFormConj f) := by
            funext r q t; simp [g5ModFormConj, g1ModSmul]
          rw [hsm]
          exact hActUniv.2.2.2.2.2.2.1 0 d (star c) _ _ hEhalf_tube (g5d_modFormConj_analytic hf),
        hSemiAct, hSemiAct⟩
    · -- Nontrivial ruling swap EJ_U (fun q => q.1 1) (![0, 1, 2], ![1, 0, 0]) = 2
      simp [EJ_U, g5dSwapPhase]
    · -- Concrete nontrivial witness at q0 = (0, ![1, 0, 0])
      obtain ⟨hq0, hAd_neg2⟩ := g5d_expInvP0_ad_y0_neg2 1
      refine ⟨(0, ![1, 0, 0]), hq0, ?_, ?_, ?_, ?_⟩
      · simp [g5ExpInvP0]
      · rw [hAd_neg2]; norm_num
      · have hI_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZConj (f1ZSmul Complex.I f1ZOne)) := by
          rw [← hSectConj]
          exact g5d_f1ZIsAnalytic_conj (g5d_f1ZIsAnalytic_smul Complex.I (g5d_f1ZIsAnalytic_one hOs hCs))
        have hSwI : g5dSwapSym (f1ZConj (f1ZSmul Complex.I f1ZOne)) = f1ZConj (f1ZSmul Complex.I f1ZOne) := by
          funext d y p; unfold g5dSwapSym f1ZConj f1ZSmul f1ZOne f1OfDrop f1DropOne; split_ifs <;> simp
        have hJ_val : J_sw (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] = -Complex.I := by
          change J_U (g5dSwapSym (f1ZConj (f1ZSmul Complex.I f1ZOne))) 0 0 ![1, 0, 0] = -Complex.I
          rw [hSwI, hJ_ana 0 _ hI_ana 0 (0, ![1, 0, 0]) hq0]
          have he1 := hEhalf_unit.2.1.2 (0, ![1, 0, 0]) hq0
          have hes1 := hEhalf_s.2.1.2 (0, ![1, 0, 0]) hq0
          simp only [one_div] at he1 hes1
          simp [g5Ad, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
            f1Piece, f1ToDrop, f1ZConj, f1ZSmul, f1ZOne, f1DropOne, he1, hes1]
        have hAdj_val : f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 0 ![1, 0, 0] = Complex.I := by
          simp [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
            f1NegMom, f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1DropOne]
        rw [hJ_val, hAdj_val]
        intro hEq
        have hIm := congrArg Complex.im hEq
        norm_num at hIm
      · change g1Act 0 (g5ExpInvP0 (1 / 2)) g1ModGen 1 ![0, 0] 1 ≠ 0
        rw [g5d_expInvP0_g1Act (1 / 2), Finset.sum_range_succ, Finset.sum_range_one]
        simp [g1ModGen]

end ProjectiveTwistorEinsteinGerms.Cards

end
