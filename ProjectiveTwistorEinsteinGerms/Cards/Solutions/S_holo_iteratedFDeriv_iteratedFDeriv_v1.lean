module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_iteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_holo_iteratedFDeriv_iteratedFDeriv_v1.cast (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → ℂ) (m m' : ℕ) (h : m = m') (y : E) (v : Fin m → E) :
    iteratedFDeriv ℂ m f y v = iteratedFDeriv ℂ m' f y (v ∘ Fin.cast h.symm) := by
  subst h
  rfl

theorem S_holo_iteratedFDeriv_iteratedFDeriv_v1 : T_holo_iteratedFDeriv_iteratedFDeriv := by
  unfold T_holo_iteratedFDeriv_iteratedFDeriv
  intro E _ _ f U x hU hf hx r k d e
  have hg : AnalyticOnNhd ℂ (fun y => iteratedFDeriv ℂ k f y e) U :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ e).comp_analyticOnNhd
      (hf.iteratedFDeriv k)
  have key : ∀ r : ℕ, ∀ y ∈ U, ∀ d : Fin r → E,
      iteratedFDeriv ℂ r (fun y => iteratedFDeriv ℂ k f y e) y d =
        iteratedFDeriv ℂ (r + k) f y (Fin.append d e) := by
    intro r
    induction r with
    | zero =>
      intro y _ d
      rw [iteratedFDeriv_zero_apply,
        S_holo_iteratedFDeriv_iteratedFDeriv_v1.cast E f k (0 + k) (Nat.zero_add k).symm y e,
        Fin.append_left_nil d e rfl]
    | succ r ih =>
      intro y hy d
      rw [iteratedFDeriv_succ_apply_left,
        ← fderiv_continuousMultilinear_apply_const_apply
          ((hg.iteratedFDeriv r) y hy).differentiableAt]
      have heq : (fun z => iteratedFDeriv ℂ r (fun y => iteratedFDeriv ℂ k f y e) z
            (Fin.tail d)) =ᶠ[𝓝 y]
          (fun z => iteratedFDeriv ℂ (r + k) f z (Fin.append (Fin.tail d) e)) := by
        filter_upwards [hU.mem_nhds hy] with z hz using ih z hz (Fin.tail d)
      rw [heq.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply
        ((hf.iteratedFDeriv (r + k)) y hy).differentiableAt]
      have hs := iteratedFDeriv_succ_apply_left (𝕜 := ℂ) (f := f) (x := y)
        (Fin.cons (d 0) (Fin.append (Fin.tail d) e))
      rw [Fin.cons_zero, Fin.tail_cons] at hs
      rw [← hs, S_holo_iteratedFDeriv_iteratedFDeriv_v1.cast E f (r + k + 1) (r + 1 + k)
        (Nat.add_right_comm r k 1) y]
      conv_rhs => rw [← Fin.cons_self_tail d, Fin.append_cons]
  exact key r x hx d

end ProjectiveTwistorEinsteinGerms.Cards
