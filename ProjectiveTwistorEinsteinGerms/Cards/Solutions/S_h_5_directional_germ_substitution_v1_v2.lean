module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_directional_germ_substitution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_directional_exp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_graph_substitution_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift


@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

private def h5GermEval {y : P9Pt} (M : ℕ) (F : (P9Pt → ℂ) → JetAlgebra M)
    (hcongr : ∀ {f g : P9Pt → ℂ}, f =ᶠ[𝓝 y] g → F f = F g)
    (hadd : ∀ {f g : P9Pt → ℂ}, AnalyticAt ℂ f y → AnalyticAt ℂ g y → F (f + g) = F f + F g)
    (hmul : ∀ {f g : P9Pt → ℂ}, AnalyticAt ℂ f y → AnalyticAt ℂ g y → F (f * g) = F f * F g)
    (hconst : ∀ c : ℂ, F (fun _ => c) = algebraMap ℂ (JetAlgebra M) c) :
    { R : D1AnalyticGerm y →ₐ[ℂ] JetAlgebra M //
      ∀ (f : P9Pt → ℂ) (hf : AnalyticAt ℂ f y), R (d1_analyticGerm_mk f hf) = F f } := by
  let R : D1AnalyticGerm y → JetAlgebra M := fun a =>
    F (d1_analyticGerm_exists_rep a).choose
  have read (f : P9Pt → ℂ) (hf : AnalyticAt ℂ f y) : R (d1_analyticGerm_mk f hf) = F f := by
    let a := d1_analyticGerm_mk f hf
    obtain ⟨hg, he⟩ := (d1_analyticGerm_exists_rep a).choose_spec
    exact hcongr ((d1_analyticGerm_mk_eq hg hf).mp he)
  exact ⟨{
    toFun := R
    map_zero' := (read (fun _ => 0) analyticAt_const).trans (by rw [hconst, map_zero])
    map_one' := (read (fun _ => 1) analyticAt_const).trans (by rw [hconst, map_one])
    map_add' := by
      intro a b
      obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
      obtain ⟨g, hg, rfl⟩ := d1_analyticGerm_exists_rep b
      change R (d1_analyticGerm_mk (f + g) (hf.add hg)) = _
      rw [read, read, read, hadd hf hg]
    map_mul' := by
      intro a b
      obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep a
      obtain ⟨g, hg, rfl⟩ := d1_analyticGerm_exists_rep b
      change R (d1_analyticGerm_mk (f * g) (hf.mul hg)) = _
      rw [read, read, read, hmul hf hg]
    commutes' := fun c => (read _ analyticAt_const).trans (hconst c) }, read⟩

private theorem h5DirExp_congr (dir : T_5_moser_directional_exp_v1)
    (M : ℕ) (V : ℕ → P9Pt → P9Pt) (y : P9Pt) {f g : P9Pt → JetAlgebra M}
    (hfg : f =ᶠ[𝓝 y] g) : finiteDirectionalExp M V f y = finiteDirectionalExp M V g y := by
  have log_congr {u v : P9Pt → JetAlgebra M} (huv : u =ᶠ[𝓝 y] v) :
      finiteDirectionalLog M V u =ᶠ[𝓝 y] finiteDirectionalLog M V v := by
    filter_upwards [huv.eventuallyEq_nhds] with z hz
    rw [dir.2.2.2.1, dir.2.2.2.1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have coeff : (fun w => jetCoeff M (u w) j) =ᶠ[𝓝 z] fun w => jetCoeff M (v w) j :=
      hz.mono fun _ h => congrArg (fun b => jetCoeff M b j) h
    rw [coeff.fderiv_eq]
  have it : ∀ n, ((finiteDirectionalLog M V)^[n]) f =ᶠ[𝓝 y]
      ((finiteDirectionalLog M V)^[n]) g := by
    intro n
    induction n with
    | zero => exact hfg
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact log_congr ih
  unfold finiteDirectionalExp
  exact Finset.sum_congr rfl fun n _ =>
    congrArg (fun b : JetAlgebra M => (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) • b) (it n).eq_of_nhds

private theorem h5DirExp_const (dir : T_5_moser_directional_exp_v1)
    (M : ℕ) (V : ℕ → P9Pt → P9Pt) (y : P9Pt) (c : JetAlgebra M) :
    finiteDirectionalExp M V (fun _ => c) y = c := by
  have log_const (a : JetAlgebra M) : finiteDirectionalLog M V (fun _ => a) = fun _ => 0 := by
    funext x
    rw [dir.2.2.2.1]
    simp
  have it (j : ℕ) : ((finiteDirectionalLog M V)^[j + 1]) (fun _ => c) = fun _ => 0 := by
    induction j with
    | zero => exact log_const c
    | succ j ih => rw [Function.iterate_succ_apply', ih, log_const]
  unfold finiteDirectionalExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [it]
    simp
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.zero_lt_succ M))).elim

private theorem h5GermCoordUnique (unique : T_d_1_analytic_graph_substitution_unique)
    (M : ℕ) (y : P9Pt) (L R : D1AnalyticGerm y →ₐ[ℂ] JetAlgebra M)
    (hcoords : ∀ i : Fin 5, (L (d1_analyticGerm_mk (fun w => w i)
        ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt y)) =
      R (d1_analyticGerm_mk (fun w => w i) ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt y))) ∧
      residue M (L (d1_analyticGerm_mk (fun w => w i)
        ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt y))) = y i) : L = R := by
  let Z := Fin 0 → ℂ
  let k : Z → P9Pt := fun _ => y
  let z : Z := 0
  let a : P9Pt → Z × P9Pt := fun w => (z, w)
  have ha : AnalyticAt ℂ a y := analyticAt_const.prod analyticAt_id
  let E := d1_analyticGerm_pullback a ha (show a y = (z, k z) from rfl)
  have hnil : IsNilpotent (parameterIdeal M) := by
    refine ⟨M + 1, ?_⟩
    change Ideal.span ({parameter M} : Set (JetAlgebra M)) ^ (M + 1) = ⊥
    rw [Ideal.span_singleton_pow, parameter_pow_succ, Ideal.span_singleton_zero]
  have coord (i : Fin 5) :
      E (d1_analyticGraph_normal k analyticAt_const i) =
        d1_analyticGerm_mk (fun w => w i) ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt y) -
          algebraMap ℂ (D1AnalyticGerm y) (y i) := rfl
  have he := unique z k analyticAt_const (parameterIdeal M) hnil (L.comp E) (R.comp E)
      (fun b => by
        obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep b
        change L (algebraMap ℂ (D1AnalyticGerm y) (f z)) =
          R (algebraMap ℂ (D1AnalyticGerm y) (f z))
        rw [L.commutes, R.commutes])
      (fun i => by simp only [AlgHom.comp_apply, coord, map_sub, AlgHom.commutes, (hcoords i).1])
      (fun i => by
        rw [← residue_kernel, RingHom.mem_ker]
        simp only [AlgHom.comp_apply, coord, map_sub, AlgHom.commutes, (hcoords i).2, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
  ext b
  let J := d1_analyticGerm_pullback (Prod.snd : Z × P9Pt → P9Pt) analyticAt_snd
    (show (z, k z).2 = y from rfl)
  have hsplit : E (J b) = b := by
    obtain ⟨f, hf, rfl⟩ := d1_analyticGerm_exists_rep b
    rfl
  have hh := DFunLike.congr_fun he (J b)
  simpa only [AlgHom.comp_apply, hsplit] using hh

theorem S_h_5_directional_germ_substitution_v1_v2
    (dir : T_5_moser_directional_exp_v1) (unique : T_d_1_analytic_graph_substitution_unique)
    (cal : T_5_ft14_step_jet_calculus_v1) (basic : T_5_jet_coeff_basic)
    (lift : T_6_jet_trunc_lift) : T_h_5_directional_germ_substitution_v1 := by
  intro M V y A hV hres hcoord
  let alg := algebraMap ℂ (JetAlgebra M)
  have han {f : P9Pt → ℂ} (hf : AnalyticAt ℂ f y) :
      ∀ r ≤ M, AnalyticAt ℂ (fun w => jetCoeff M (alg (f w)) r) y := by
    intro r _
    have he : (fun w => jetCoeff M (alg (f w)) r) = fun w => if r = 0 then f w else 0 :=
      funext fun w => (basic M).2.2.2.1 _ r
    rw [he]
    split_ifs
    · exact hf
    · exact analyticAt_const
  let H : ℂ → P9Pt := fun ε d => jetLift M (A d) ε
  have H0 : H 0 = y := funext fun d => (cal.1.1 M _).trans (hres d)
  have Hhol : AnalyticAt ℂ H 0 := by
    apply analyticAt_pi_iff.mpr
    intro d
    change AnalyticAt ℂ (jetLift M (A d)) 0
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  let F : (P9Pt → ℂ) → JetAlgebra M := fun f => finiteDirectionalExp M V (alg ∘ f) y
  let G : (P9Pt → ℂ) → JetAlgebra M := fun f => jetTrunc M (f ∘ H)
  let L := h5GermEval M F
    (fun e => h5DirExp_congr dir M V y (e.mono fun _ h => congrArg alg h))
    (fun {f g} hf hg => by
      have he : alg ∘ (f + g) = (alg ∘ f) + (alg ∘ g) := funext fun _ => map_add alg _ _
      exact (congrArg (fun u => finiteDirectionalExp M V u y) he).trans
        (dir.2.2.2.2.1 M V y hV _ _ (han hf) (han hg)))
    (fun {f g} hf hg => by
      have he : alg ∘ (f * g) = (alg ∘ f) * (alg ∘ g) := funext fun _ => map_mul alg _ _
      exact (congrArg (fun u => finiteDirectionalExp M V u y) he).trans
        (dir.2.2.2.2.2 M V y hV _ _ (han hf) (han hg)))
    (fun c => h5DirExp_const dir M V y (alg c))
  let R := h5GermEval M G
    (fun e => cal.1.2.1 M ((show Tendsto H (𝓝 0) (𝓝 y) from H0 ▸ Hhol.continuousAt).eventually e))
    (fun hf hg => cal.1.2.2.2.2.2.1 M (hf.comp_of_eq Hhol H0) (hg.comp_of_eq Hhol H0))
    (fun hf hg => cal.1.2.2.2.2.2.2.1 M (hf.comp_of_eq Hhol H0) (hg.comp_of_eq Hhol H0))
    (fun c => cal.1.2.2.1 M c)
  have eqLR : L.1 = R.1 := h5GermCoordUnique unique M y _ _ fun d => by
    have ha : AnalyticAt ℂ (fun w : P9Pt => w d) y :=
      (ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt y
    let b := d1_analyticGerm_mk (fun w : P9Pt => w d) ha
    have hL : L.1 b = A d := (L.2 _ ha).trans (hcoord d)
    have hR : R.1 b = A d := (R.2 _ ha).trans (lift M (A d))
    exact ⟨hL.trans hR.symm, (congrArg (residue M) hL).trans (hres d)⟩
  intro f hf
  exact (L.property f hf).symm.trans ((DFunLike.congr_fun eqLR (d1_analyticGerm_mk f hf)).trans
    (R.property f hf))

end ProjectiveTwistorEinsteinGerms.Cards

end
