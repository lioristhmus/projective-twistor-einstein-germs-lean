module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_fixed_cone_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_module_coordinate_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quadric_cover_v5
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem fixedWindow
    (coord : T_h_3_realized_module_coordinate_v5)
    {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {Z : D → IndependentOperatorTuple κ}
    {f : D × MPt → MPt} {h : D → CalibratedAffineHom ι κ}
    {p : D} {l : H4NativeLinkV6 D ι κ} {μ : D × MPt}
    (hl : l.valid O Z f h p) (m : μ ∈ l.Ω) :
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    let W := Y μ.1
    (∀ j, W.UOp j ⊆ f1ConicSector) → OpIsLocallyStandardModuleAtV2 W μ.2 →
    ∀ q ∈ l.St, ContinuousAt (l.χ μ) q ∧
      ∃ F : H3FibreWindowV5, H3FibreWindowFitsV5 Y μ l.j l.b F ∧ (l.χ μ) ⁻¹' F.V ∈ 𝓝 q := by
  intro Y W hu hs q hq
  obtain ⟨_,hb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,_,sub,_,_,ach,_,_,_,_,_,_,_,atμ⟩ := hl
  have cont := (ach (μ,q) ⟨m,hq⟩).continuousAt.comp (f := fun v : H3ModQ => (μ,v))
    (continuousAt_const.prodMk continuousAt_id)
  have head := atμ μ m
  obtain ⟨_,pw,_,_,_,_,_,_,_,inc,_⟩ := head
  have hv : l.χ μ q ∈ l.b.V := by
    have hR := inc (mem_image_of_mem (l.χ μ) hq)
    have hU := (sub (chosen_axis_mem hR hr hr one_ne_zero).1).2.1
    change (![l.χ μ q 0,l.χ μ q 1] : H3ModQ) ∈ l.b.V at hU
    rwa [vecEta] at hU
  obtain ⟨V,r,F,G,ho,_,hz,ss,_,h1,h2,h3,_⟩ := coord Y _ _ hb μ pw hu hs _ hv
  exact ⟨cont,⟨l.χ μ q,V,r,F,G⟩,⟨hb,pw,ss,h1,h2,h3⟩,cont (ho.mem_nhds hz)⟩
theorem S_h_4_fixed_cone_return_v6_v1
    (coord : T_h_3_realized_module_coordinate_v5)
    (cone : T_h_3_quadric_cover_v5) :
    T_h_4_fixed_cone_return_v6 := by
  classical
  intro D ι κ β E _ _ O Z f h p A n r L V μ η Y W live act ck total he full sector std
  let K := fun i => {q : H3ModQ | ∀ y ∈ closedBall (0 : H3ModQ) η, (μ,q+y) ∈ A.core i}
  have sub (i) (q : H3ModQ) (h : q ∈ K i) : (μ,q) ∈ A.core i := by
    simpa only [add_zero] using h 0 (mem_closedBall_self he.le)
  have compact (i) : IsCompact (K i) := by
    have h : IsClosed (K i) := by
      have eq : K i = ⋂ y ∈ closedBall (0 : H3ModQ) η,
          (fun q : H3ModQ => (μ,q+y)) ⁻¹' A.core i := by
        ext u; simp [K]
      rw [eq]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        (ck i).isClosed.preimage (continuous_const.prodMk (continuous_id.add continuous_const))
    exact ((ck i).image continuous_snd).of_isClosed_subset h (fun z hz => ⟨(μ,z),sub i z hz,rfl⟩)
  have fix (i) (z : ↥(K i)) :
      ∃ (d : Fin n) (F : H3FibreWindowV5) (ρ : ℝ),
        r d = i ∧ H3FibreWindowFitsV5 Y μ (L d).j (L d).b F ∧ 0 < ρ ∧
        ∀ u ∈ ball z.val ρ, (μ,u) ∈ A.core i ∧ u ∈ V d ∧ (L d).χ μ u ∈ F.V := by
    obtain ⟨d,eq,mem⟩ := total i _ (sub i z.val z.property)
    obtain ⟨F,fit,win⟩ := (fixedWindow coord (live d).1 (act d) sector std _ ((live d).2.2 mem)).2
    obtain ⟨ρ,hρ,m⟩ := Metric.mem_nhds_iff.mp (inter_mem ((live d).2.1.mem_nhds mem) win)
    refine ⟨d,F,min ρ η,eq,fit,lt_min hρ he,?_⟩
    intro u hu
    have hw : u-z.val ∈ closedBall (0 : H3ModQ) η := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact ((mem_ball.mp hu).trans_le (min_le_right _ _)).le
    refine ⟨?_,m (ball_subset_ball (min_le_left _ _) hu)⟩
    simpa only [add_sub_cancel] using z.property _ hw
  choose d F ρ ht using fix
  have ex (i) := (compact i).elim_finite_subcover (fun z : ↥(K i) => ball z.val (ρ i z))
    (fun _ => isOpen_ball) (fun q hq =>
      mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (ht i ⟨q,hq⟩).2.2.1⟩)
  choose s hs using ex
  let α := (i : Fin A.M) × ↥(s i)
  let ix := fun b : α => d b.1 b.2.val
  let σ := fun b => A.angle (r (ix b))
  let P := fun b : α => ball b.2.val.val (ρ b.1 b.2.val)
  have shape (i : α) : IsOpen (P i) ∧ IsPreconnected (P i) ∧ (P i).Nonempty :=
    ⟨isOpen_ball,(convex_ball _ _).isPreconnected,_,mem_ball_self (ht i.1 i.2.val).2.2.1⟩
  have all (γ : P1P1Chart) (w : ℂ × ℂ) :
      ∃ b : α, ∃ q ∈ P b, P1P1Same γ.1 γ.2 w (σ b).1 (σ b).2 (q 0,q 1) := by
    obtain ⟨i,q,eq,hq⟩ := full γ w
    have hi : q ∈ K i := by
      intro y hy
      apply hq
      rw [mem_closedBall,Prod.dist_eq,dist_self,dist_eq_norm,add_sub_cancel_left]
      exact max_le he.le (by simpa only [mem_closedBall,dist_zero_right] using hy)
    obtain ⟨z,m,g⟩ := mem_iUnion₂.mp (hs i hi)
    refine ⟨⟨i,z,m⟩,q,g,?_⟩
    have e₀ : σ ⟨i,z,m⟩ = A.angle i := congrArg A.angle (ht i z).1
    rw [e₀]
    exact eq
  obtain ⟨Z₀,hZ,cov,cont,member,pos⟩ := cone σ P shape all
  refine ⟨α,inferInstance,ix,fun b => F b.1 b.2.val,Z₀,?_,cov,pos⟩
  intro b
  obtain ⟨eq,fit,_,inc⟩ := ht b.1 b.2.val
  refine ⟨fit,(hZ b).1,(hZ b).2.1,(hZ b).2.2,cont b,?_,?_⟩
  · intro z mz
    have q := (inc _ (member b z mz).2).2.1
    have ct := (fixedWindow coord (live (ix b)).1 (act _) sector std _ ((live _).2.2 q)).1
    exact Tendsto.comp ct (cont b z mz)
  · intro z mz
    have v := member b z mz
    have a := inc _ v.2
    refine ⟨v.1,?_,a.2⟩
    change (μ,_) ∈ A.core (r (d b.1 b.2.val))
    rw [eq]
    exact a.1

end ProjectiveTwistorEinsteinGerms.Cards
end
