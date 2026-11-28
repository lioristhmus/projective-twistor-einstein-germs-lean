module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_family_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_sublevel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_plaque
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set WithLp

/-- Bound acceleration on the larger parent first. Only then shrink transverse
positions and free coordinates together, with the bound kept fixed. -/
theorem S_4_2_short_family_graph_v1 (hE : T_4_2_hit_estimates)
    (hP : T_4_2_short_free_parent) (hN : T_4_2_short_graph_coordinates)
    (hCauchy : T_4_2_short_graph_cauchy) (hsub : T_4_2_short_graph_sublevel)
    (hplaque : T_4_2_short_hit_plaque) : T_4_2_short_family_graph := by
  intro ρ₀ R K T hR hRT hρ
  dsimp only
  have hT : 0 < T := by linarith
  let d := T/32
  have hd : 0 < d := div_pos hT (by norm_num)
  let C := 4*ρ₀/d^2
  have hC : 0 ≤ C := by dsimp [C]; have : 0 < ρ₀ := hR.trans hρ; positivity
  let δ := min (min d R) ((1/72)/(C+1))
  have hdR : δ ≤ R := (min_le_left ..).trans (min_le_right ..)
  have hdd : δ ≤ d := (min_le_left ..).trans (min_le_left ..)
  have hδ : 0 < δ := lt_min (lt_min hd hR) (div_pos (by norm_num) (by linarith))
  have hsize : δ*(C+1) ≤ 1/72 := (le_div_iff₀ (by linarith : 0 < C+1)).mp (min_le_right ..)
  have hmargin : (36*δ)*C < 1/2 := by nlinarith only [hsize,hδ]
  refine ⟨hδ,hdR,hC,hmargin,?_⟩
  intro g F γ hf c w hw
  have hdata := hf
  obtain ⟨_,_,_,_,_,_,_,_,hposition,hanalytic,_⟩ := hdata
  let x := hitBase c w
  let k := canonDir F c w
  let p := (p1Hat c.1,p1Hat c.2)
  obtain ⟨hxδ,h3,h4⟩ := hw
  have hx : ‖x‖ < R := hxδ.trans_le hdR
  obtain ⟨hkbound,_,hk⟩ := (hE g F γ ρ₀ R K T hf).1 c w hx h3 h4
  obtain ⟨θ,hθ,hθ0,hθall⟩ := hP g F γ ρ₀ R K T hf c w ⟨hx,h3,h4⟩
  have heq : 4*d = T/8 := by dsimp [d]; ring
  let U := ball (0:ℂ) δ
  let W := ball (0:ℂ) (4*d)
  have hUW : U ⊆ W := ball_subset_ball (by linarith : δ ≤ 4*d)
  have hθW : DifferentiableOn ℂ θ W := by simpa only [W,heq] using hθ
  have htW (u : ℂ) (hu : u ∈ W) :
      ‖θ u‖ ≤ 4*‖u‖ ∧ ‖θ u‖ < T/2 ∧ γ x k (θ u) p = u := by
    have hi := hθall u (by simpa only [W,heq] using hu)
    exact ⟨hi.1,hi.2.1,hi.2.2.1⟩
  let G := fun u => (toLp 2 (γ x k (θ u)) : EuclideanSpace ℂ Index)
  have hG : DifferentiableOn ℂ G W := by
    intro u hu
    have ht : ‖θ u‖ < T := by linarith [(htW u hu).2.1]
    have hm : (x,k,θ u) ∈ flowDom R K T := ⟨hx,hk,ht⟩
    have hargs : DifferentiableAt ℂ (fun u => (x,k,θ u)) u :=
      (differentiableAt_const x).prodMk ((differentiableAt_const k).prodMk
        ((hθW u hu).differentiableAt (isOpen_ball.mem_nhds hu)))
    have hcomp := (hanalytic _ hm).differentiableAt.comp u hargs
    have hL := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index => ℂ)).symm.differentiableAt.comp u hcomp
    exact hL.differentiableWithinAt
  have hM (u : ℂ) (hu : u ∈ W) : ‖(G u).ofLp‖ ≤ ρ₀ :=
    (hposition x k (θ u) hx hk (by linarith [(htW u hu).2.1])).le
  have jets := hCauchy G d ρ₀ hd (hR.trans hρ).le hG hM
  have hcoord (u : ℂ) (hu : u ∈ U) : G u p = u := (htW _ (hUW hu)).2.2
  have hj (u : ℂ) (hu : u ∈ U) : HasDerivAt G (deriv G u) u ∧
      HasDerivAt (deriv G) (deriv (deriv G) u) u ∧ 1 ≤ ‖deriv G u‖ ∧
      ‖deriv (deriv G) u‖ ≤ C ∧ ‖G u‖ ≤ 36*δ := by
    obtain ⟨hG1,hG2,hA⟩ := jets u (ball_subset_ball hdd hu)
    obtain ⟨_, h2norm, _, hspeed⟩ := hN G U p isOpen_ball hcoord u hu hG1.differentiableAt
    obtain ⟨ht1,ht2,_⟩ := htW u (hUW hu)
    have hlin := (hE g F γ ρ₀ R K T hf).2.1 x k (θ u) hx hk (by linarith)
    have hp : ‖γ x k (θ u)‖ ≤ ‖γ x k (θ u)-x-(θ u) • k‖ + ‖x‖ + ‖θ u‖ * ‖k‖ := by
      calc
        ‖γ x k (θ u)‖ = ‖(γ x k (θ u)-x-(θ u) • k)+x+(θ u) • k‖ := by congr 1; abel
        _ ≤ _ := by
          rw [← norm_smul]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hkbound (norm_nonneg (θ u))
    have huδ := mem_ball_zero_iff.mp hu
    change ‖G u‖ ≤ 2 * ‖γ x k (θ u)‖ at h2norm
    change ‖x‖ < δ at hxδ
    change ‖θ u‖ * ‖k‖ ≤ _ at hmul
    refine ⟨hG1,hG2,hspeed,hA,?_⟩
    linarith
  have hm' : 36*δ*C ≤ (1:ℝ)^2 := by linarith
  have hθU := hθW.mono hUW
  refine ⟨θ,hθ0,hθU,fun u hu => (htW _ (hUW hu)).2,hj,?_⟩
  intro r hr
  have hsub' := hsub G (deriv G) (deriv (deriv G)) U 1 C (36*δ) (convex_ball _ _)
    (by norm_num) (by positivity) hm' hj r hr
  have hpl := hplaque g F γ ρ₀ R K T hf x k hx hk U θ p (convex_ball _ _) hθU.continuousOn
    (fun u hu => ⟨by linarith [(htW _ (hUW hu)).2.1], hcoord u hu⟩)
    (deriv G) (deriv (deriv G)) 1 C (36*δ) (by norm_num) (by positivity) hm' hj r hr
  exact ⟨hsub'.1,hpl.1,hpl.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
