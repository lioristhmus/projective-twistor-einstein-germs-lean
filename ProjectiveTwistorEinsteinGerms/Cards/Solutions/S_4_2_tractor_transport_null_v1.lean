module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_canonical_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_metric_conservation
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_transport_null_v1.trVec_hasDerivAt {f : ℂ → Point} {f' : Point} {s : ℂ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun r => trVec 0 (f r) 0) (trVec 0 f' 0) s := by
  rw [hasDerivAt_pi]
  intro l
  by_cases h0 : l = 0
  · have e : (fun r => trVec 0 (f r) 0 l) = fun _ => (0 : ℂ) := by
      funext r
      simp [trVec, h0]
    have e2 : trVec 0 f' 0 l = 0 := by simp [trVec, h0]
    rw [e, e2]
    exact hasDerivAt_const s 0
  · by_cases h5 : l = 5
    · have e : (fun r => trVec 0 (f r) 0 l) = fun _ => (0 : ℂ) := by
        funext r
        simp [trVec, h5]
      have e2 : trVec 0 f' 0 l = 0 := by simp [trVec, h5]
      rw [e, e2]
      exact hasDerivAt_const s 0
    · have e : (fun r => trVec 0 (f r) 0 l) = fun r => f r (trUnIdx l) := by
        funext r
        simp [trVec, h0, h5]
      have e2 : trVec 0 f' 0 l = f' (trUnIdx l) := by simp [trVec, h0, h5]
      rw [e, e2]
      exact hasDerivAt_pi.mp hf _

theorem S_4_2_tractor_transport_null_v1.trVec_neg (μ : Point) :
    trVec 0 (-μ) 0 = -trVec 0 μ 0 := by
  funext l
  simp only [trVec, Pi.neg_apply]
  split_ifs <;> simp

theorem S_4_2_tractor_transport_null_v1 (hL : T_4_2_tractor_linear)
    (hA : T_4_tractor_canonical_algebra) (hPar : T_4_2_tractor_transport_parallel)
    (hCons : T_4_2_geodesic_metric_conservation) : T_4_2_tractor_transport_null := by
  unfold T_4_2_tractor_transport_null
  intro Λ g γ P ρ₀ R K T hball hflow hP hρ x k hx hk hnull t ht
  obtain ⟨-, -, -, hconn, -⟩ := hL
  have hadd : ∀ (y v : Point) (u u' : Fin 6 → ℂ),
      trConn Λ g y v (u + u') = trConn Λ g y v u + trConn Λ g y v u' :=
    fun y v u u' => (hconn Λ g y v 0 u u' 1).1
  have hsmul : ∀ (y v : Point) (c : ℂ) (u : Fin 6 → ℂ),
      trConn Λ g y v (c • u) = c • trConn Λ g y v u :=
    fun y v c u => (hconn Λ g y v 0 u 0 c).2.1
  have hA' := hA
  unfold T_4_tractor_canonical_algebra at hA'
  have hPar' := hPar
  unfold T_4_2_tractor_transport_parallel at hPar'
  obtain ⟨-, hfield⟩ := hPar' Λ g γ P ρ₀ R K T hball hflow hP hρ x k hx hk
  have hCons' := hCons
  unfold T_4_2_geodesic_metric_conservation at hCons'
  have hT0 : 0 < T := lt_of_le_of_lt (norm_nonneg t) ht
  obtain ⟨-, hd0, hγ''⟩ := hflow.2 x k hx hk
  have hD : ∀ u : ℂ → (Fin 6 → ℂ), (∀ s ∈ Metric.ball (0 : ℂ) T,
      HasDerivAt u (-trConn Λ g (γ x k s) (deriv (γ x k) s) (u s)) s) →
      (P x k t).mulVec (u 0) = u t := fun u hu =>
    hfield (Metric.ball 0 T) u Metric.isOpen_ball (convex_ball 0 T) (Metric.mem_ball_self hT0)
      (fun s hs => mem_ball_zero_iff.mp hs) hu t (mem_ball_zero_iff.mpr ht)
  have hn : ∀ s : ℂ, ‖s‖ < T →
      metricPair (g (γ x k s)) (deriv (γ x k) s) (deriv (γ x k) s) = 0 := fun s hs => by
    rw [hCons' g ρ₀ R K T γ hball hflow hρ x k s hx hk hs, hnull]
  have hcθ : ∀ s : ℂ, ‖s‖ < T →
      trConn Λ g (γ x k s) (deriv (γ x k) s) (trTheta (deriv (γ x k) s)) =
        trVec 0 (christoffelAction g (γ x k s) (deriv (γ x k) s) (deriv (γ x k) s)) 0 := by
    intro s hs
    rw [show trTheta (deriv (γ x k) s) = trVec 0 (deriv (γ x k) s) 0 from rfl,
      (hA' Λ g (γ x k s) (deriv (γ x k) s) (deriv (γ x k) s) 0 0).2.2.1, hn s hs, neg_zero,
      mul_zero]
  have hθd : ∀ s : ℂ, ‖s‖ < T → HasDerivAt (fun r => trTheta (deriv (γ x k) r))
      (-trVec 0 (christoffelAction g (γ x k s) (deriv (γ x k) s) (deriv (γ x k) s)) 0) s := by
    intro s hs
    rw [← S_4_2_tractor_transport_null_v1.trVec_neg]
    exact S_4_2_tractor_transport_null_v1.trVec_hasDerivAt (hγ'' s hs)
  have hI := hD (fun _ => trI Λ) (fun s _ => by
    show HasDerivAt (fun _ => trI Λ) (-trConn Λ g (γ x k s) (deriv (γ x k) s) (trI Λ)) s
    rw [show trConn Λ g (γ x k s) (deriv (γ x k) s) (trI Λ) = 0 from
      (hA' Λ g (γ x k s) (deriv (γ x k) s) 0 0 0).1, neg_zero]
    exact hasDerivAt_const s (trI Λ))
  have hθ := hD (fun r => trTheta (deriv (γ x k) r)) (fun s hs => by
    have hs' := mem_ball_zero_iff.mp hs
    show HasDerivAt (fun r => trTheta (deriv (γ x k) r))
      (-trConn Λ g (γ x k s) (deriv (γ x k) s) (trTheta (deriv (γ x k) s))) s
    rw [hcθ s hs']
    exact hθd s hs')
  have hX := hD (fun r => trX - r • trTheta (deriv (γ x k) r)) (fun s hs => by
    have hs' := mem_ball_zero_iff.mp hs
    show HasDerivAt (fun r => trX - r • trTheta (deriv (γ x k) r))
      (-trConn Λ g (γ x k s) (deriv (γ x k) s) (trX - s • trTheta (deriv (γ x k) s))) s
    have h := (hasDerivAt_const s trX).sub ((hasDerivAt_id' s).smul (hθd s hs'))
    convert h using 1
    rw [sub_eq_add_neg trX, hadd, ← neg_smul s (trTheta (deriv (γ x k) s)), hsmul, hcθ s hs',
      show trX = trVec 0 0 1 from rfl,
      (hA' Λ g (γ x k s) (deriv (γ x k) s) 0 0 0).2.1,
      show trTheta (deriv (γ x k) s) = trVec 0 (deriv (γ x k) s) 0 from rfl,
      smul_neg s (trVec 0 (christoffelAction g (γ x k s) (deriv (γ x k) s)
        (deriv (γ x k) s)) 0), one_smul, neg_smul s]
    abel)
  rw [hd0] at hθ
  rw [zero_smul, sub_zero] at hX
  exact ⟨hI, hθ, hX⟩

end ProjectiveTwistorEinsteinGerms.Cards
