module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_joint_taylor_line_test_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

private theorem e5v_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (p x : E) :
    ∀ k : ℕ, ∀ t : ℂ, p + t • x ∈ U →
      iteratedDeriv k (fun s : ℂ => f (p + s • x)) t = iteratedFDeriv ℂ k f (p + t • x) (fun _ => x) := by
  intro k
  induction k with
  | zero =>
    intro t _
    rw [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {s : ℂ | p + s • x ∈ U} :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hev : iteratedDeriv k (fun s : ℂ => f (p + s • x)) =ᶠ[𝓝 t]
        (fun s => iteratedFDeriv ℂ k f (p + s • x) (fun _ => x)) :=
      Filter.Eventually.mono (hopen.mem_nhds ht) (fun s hs => ih s hs)
    rw [hev.deriv_eq]
    have hF_diff : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) (p + t • x) :=
      ((hf (p + t • x) ht).contDiffAt (n := (k + 1 : ℕ))).differentiableAt_iteratedFDeriv (m := k)
        (by exact_mod_cast Nat.lt_succ_self k)
    have hline : HasDerivAt (fun s : ℂ => p + s • x) x t := by
      simpa only [Pi.add_def, id_eq, one_smul, zero_add] using HasDerivAt.add (hasDerivAt_const t p) ((hasDerivAt_id t).smul_const x)
    have hcomp1 : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ k f (p + s • x))
        (fderiv ℂ (iteratedFDeriv ℂ k f) (p + t • x) x) t :=
      hF_diff.hasFDerivAt.comp_hasDerivAt t hline
    let happly : (ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ) →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ (fun _ => x)
    have hcomp2' := happly.hasFDerivAt.comp_hasDerivAt t hcomp1
    have hcomp2 : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ k f (p + s • x) (fun _ => x))
        (fderiv ℂ (iteratedFDeriv ℂ k f) (p + t • x) x (fun _ => x)) t := hcomp2'
    rw [hcomp2.deriv, iteratedFDeriv_succ_apply_left]
    rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

private lemma e5v_coeff {f : P → ℂ} {p : P} (hf : AnalyticAt ℂ f p) (v : P) (n : ℕ) :
    ampTaylorCoeff (fun t : ℂ => f (p + t • v)) n =
      (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f p (fun _ => v) := by
  have hn : AnalyticOnNhd ℂ f {x | AnalyticAt ℂ f x} := fun _ h => h
  have ho : IsOpen {x | AnalyticAt ℂ f x} := isOpen_iff_mem_nhds.mpr fun _ hx =>
    AnalyticAt.eventually_analyticAt hx
  have h := e5v_line ho hn p v n 0 (by simpa using hf)
  simpa only [ampTaylorCoeff, zero_smul, add_zero] using
    congrArg (fun z : ℂ => (n.factorial : ℂ)⁻¹ • z) h

/-- Truncate the actual expansion and use its symmetric diagonal to write the
result, retaining the complete (not just diagonal) jets of the input. -/
private lemma e5v_full {f : P → ℂ} {p : P} (hf : AnalyticAt ℂ f p) (N : ℕ) :
    h5JetEq N p f (fun y => ∑ n ∈ Finset.range (N+1),
      ampTaylorCoeff (fun t : ℂ => f (p + t • (y-p))) n) := by
  obtain ⟨s,r,hs⟩ := hf
  let c : FormalMultilinearSeries ℂ P ℂ := fun n => if n ≤ N then s n else 0
  have fin : ∀ n, N+1 ≤ n → c n = 0 := fun n hn => ite_eq_right (by omega)
  have keep : ∀ n ≤ N, c n = s n := fun n hn => ite_eq_left hn
  let g := fun y => c.sum (y-p)
  have hg0 := (c.hasFiniteFPowerSeriesOnBall_of_finite fin).toHasFPowerSeriesOnBall.comp_sub p
  have hg : HasFPowerSeriesOnBall g c p ⊤ := by simpa [g] using hg0
  have expand : g = fun y => ∑ n ∈ Finset.range (N+1),
      ampTaylorCoeff (fun t : ℂ => f (p + t • (y-p))) n := by
    funext y
    change c.sum (y-p) = _
    rw [c.sum_of_finite fin]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [keep n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), e5v_coeff hs.analyticAt,
      ← hs.factorial_smul (y-p) n, smul_comm, ← smul_assoc, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]
  rw [← expand]
  refine ⟨hs.analyticAt, hg.analyticAt, ?_⟩
  intro n hn
  ext v
  rw [hs.iteratedFDeriv_eq_sum_of_completeSpace, hg.iteratedFDeriv_eq_sum_of_completeSpace,
    keep n hn]

theorem S_e_5_joint_taylor_line_test_v5_v1 (readCoeff : T_6_jet_coeff_trunc_formula) :
    T_e_5_joint_taylor_line_test_v5 := by
  intro P _ _ _ N p f g hf hg
  constructor
  · intro h v
    unfold jetTrunc jetTruncPoly
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [e5v_coeff hf, e5v_coeff hg, h.2.2 n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  · intro h
    have same : (fun y => ∑ n ∈ Finset.range (N+1),
        ampTaylorCoeff (fun t : ℂ => f (p + t • (y-p))) n) =
        fun y => ∑ n ∈ Finset.range (N+1),
        ampTaylorCoeff (fun t : ℂ => g (p + t • (y-p))) n := by
      funext y
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have he := congrArg (fun a => jetCoeff N a n) (h (y-p))
      rw [readCoeff, readCoeff, ite_eq_left hn', ite_eq_left hn'] at he
      exact he
    have e := e5v_full hf N
    rw [same] at e
    exact ⟨hf,hg,fun n hn => (e.2.2 n hn).trans ((e5v_full hg N).2.2 n hn).symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
