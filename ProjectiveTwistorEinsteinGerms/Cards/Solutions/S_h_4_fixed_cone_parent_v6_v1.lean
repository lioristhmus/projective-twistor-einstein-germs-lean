module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_fixed_cone_parent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quadric_cover_v5
import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

theorem S_h_4_fixed_cone_parent_v6_v1
    (cone : T_h_3_quadric_cover_v5) :
    T_h_4_fixed_cone_parent_v6 := by
  classical
  intro D ι β E _ _ A n r V μ η live ck total he full
  let K := fun i => {q : H3ModQ | ∀ ν ∈ closedBall μ η,
    ∀ y ∈ closedBall (0 : H3ModQ) η, (ν,q+y) ∈ A.core i}
  have sub (i) (q : H3ModQ) (h : q ∈ K i) : (μ,q) ∈ A.core i := by
    simpa only [add_zero] using h μ (mem_closedBall_self he.le) 0 (mem_closedBall_self he.le)
  have compact (i) : IsCompact (K i) := by
    have h : IsClosed (K i) := by
      have eq : K i = ⋂ ν ∈ closedBall μ η, ⋂ y ∈ closedBall (0 : H3ModQ) η,
          (fun q : H3ModQ => (ν,q+y)) ⁻¹' A.core i := by
        ext u; simp [K]
      rw [eq]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ =>
          (ck i).isClosed.preimage (continuous_const.prodMk (continuous_id.add continuous_const))
    exact ((ck i).image continuous_snd).of_isClosed_subset h (fun z hz => ⟨(μ,z),sub i z hz,rfl⟩)
  have fix (i) (z : ↥(K i)) :
      ∃ (d : Fin n) (ρ : ℝ),
        r d = i ∧ 0 < ρ ∧
        ∀ u ∈ ball z.val ρ, u ∈ V d ∧ ∀ ν ∈ closedBall μ η, (ν,u) ∈ A.core i := by
    obtain ⟨d,eq,mem⟩ := total i _ (sub i z.val z.property)
    obtain ⟨ρ,hρ,m⟩ := Metric.mem_nhds_iff.mp ((live d).mem_nhds mem)
    refine ⟨d,min ρ η,eq,lt_min hρ he,?_⟩
    intro u hu
    have hw : u-z.val ∈ closedBall (0 : H3ModQ) η := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact ((mem_ball.mp hu).trans_le (min_le_right _ _)).le
    refine ⟨m (ball_subset_ball (min_le_left _ _) hu),?_⟩
    intro ν hν
    simpa only [add_sub_cancel] using z.property _ hν _ hw
  choose d ρ ht using fix
  have ex (i) := (compact i).elim_finite_subcover (fun z : ↥(K i) => ball z.val (ρ i z))
    (fun _ => isOpen_ball) (fun q hq =>
      mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (ht i ⟨q,hq⟩).2.1⟩)
  choose s hs using ex
  let α := (i : Fin A.M) × ↥(s i)
  let ix := fun b : α => d b.1 b.2.val
  let σ := fun b => A.angle (r (ix b))
  let P := fun b : α => ball b.2.val.val (ρ b.1 b.2.val)
  have shape (i : α) : IsOpen (P i) ∧ IsPreconnected (P i) ∧ (P i).Nonempty :=
    ⟨isOpen_ball,(convex_ball _ _).isPreconnected,_,mem_ball_self (ht i.1 i.2.val).2.1⟩
  have all (γ : P1P1Chart) (w : ℂ × ℂ) :
      ∃ b : α, ∃ q ∈ P b, P1P1Same γ.1 γ.2 w (σ b).1 (σ b).2 (q 0,q 1) := by
    obtain ⟨i,q,eq,hq⟩ := full γ w
    have hi : q ∈ K i := by
      intro ν hν y hy
      apply hq
      rw [mem_closedBall,Prod.dist_eq,dist_eq_norm (q+y),add_sub_cancel_left]
      exact max_le (mem_closedBall.mp hν) (by simpa only [mem_closedBall,dist_zero_right] using hy)
    obtain ⟨z,m,g⟩ := mem_iUnion₂.mp (hs i hi)
    refine ⟨⟨i,z,m⟩,q,g,?_⟩
    have e₀ : σ ⟨i,z,m⟩ = A.angle i := congrArg A.angle (ht i z).1
    rw [e₀]
    exact eq
  obtain ⟨Z₀,hZ,cov,cont,member,pos⟩ := cone σ P shape all
  refine ⟨α,inferInstance,ix,Z₀,?_,cov,pos⟩
  intro b
  obtain ⟨eq,_,inc⟩ := ht b.1 b.2.val
  refine ⟨(hZ b).1,(hZ b).2.1,(hZ b).2.2,cont b,?_⟩
  intro z mz
  have v := member b z mz
  have a := inc _ v.2
  refine ⟨v.1,a.1,?_⟩
  change ∀ ν ∈ closedBall μ η, (ν,_) ∈ A.core (r (d b.1 b.2.val))
  rw [eq]
  exact a.2

end ProjectiveTwistorEinsteinGerms.Cards
end
