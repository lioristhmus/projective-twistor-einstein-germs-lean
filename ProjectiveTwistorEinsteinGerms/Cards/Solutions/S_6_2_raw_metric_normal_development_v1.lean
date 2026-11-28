module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_raw_metric_normal_development
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_complex_geodesic_endpoint
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section RawMetricNormalDevelopment

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator Filter Set Metric
open scoped Topology BigOperators

/-- Develop a given nondegenerate analytic raw metric, with its actual
connection. The inverse used for physical slices belongs to the very
exponential whose radial curves obey the complex geodesic equation. -/
theorem S_6_2_raw_metric_normal_development_v1.rawMetricNormalDevelopment
    (compactParameterInverse : T_6_2_compact_parameter_inverse) (exp : T_4_1_uniform_geodesic_flow)
    (complexODE : T_4_2_complex_geodesic_endpoint) (g : ℂ → MetricField)
    (hol : ∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 a b) (0,0))
    (unit : (g 0 0).det ≠ 0) :
    let Γ := fun u : ℂ × Point => connection (g u.1) (ordinaryMetricInverse (g u.1)) u.2
    ∃ (d r : ℝ) (χ I : ℂ × Point → Point) (U V : Set (ℂ × Point)),
      0 < d ∧ 0 < r ∧ IsOpen U ∧ ((0:ℂ),(0:Point)) ∈ U ∧ IsOpen V ∧ ((0:ℂ),(0:Point)) ∈ V ∧
      AnalyticOnNhd ℂ χ (ball (0:ℂ) d ×ˢ ball (0:Point) r) ∧ AnalyticOnNhd ℂ I V ∧
      (∀ u ∈ U, I (u.1,χ u) = u.2) ∧ (∀ v ∈ V, χ (v.1,I v) = v.2) ∧
      (∀ᶠ e in 𝓝 (0:ℂ), I (e,0) = 0 ∧ HasFDerivAt (fun x => I (e,x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      ∀ e ∈ ball (0:ℂ) d, χ (e,0) = 0 ∧
        HasFDerivAt (fun x => χ (e,x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        ∀ (k : Point) (t : ℂ), t • k ∈ ball (0:Point) r →
          let γ := fun s : ℂ => χ (e,s • k)
          HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
            Γ (e,γ t) a b m * deriv γ t a * deriv γ t b)) t := by
  intro Γ
  have aΓ : AnalyticAt ℂ Γ (0,0) := by
    apply AnalyticAt.pi; intro a
    apply AnalyticAt.pi; intro b
    apply AnalyticAt.pi; intro m
    exact GenericAnalyticGeodesic.analyticAt_connection_joint g hol unit a b m
  let B := ‖Γ (0,0)‖ + 1
  have bounded := aΓ.continuousAt.norm.eventually_lt (continuousAt_const (y := B))
    (show ‖Γ (0,0)‖ < B by dsimp [B]; linarith)
  obtain ⟨d,hd,region⟩ := Metric.mem_nhds_iff.mp (aΓ.eventually_analyticAt.and bounded)
  have inDomain {u : ℂ × Point} (hu : u ∈ ball (0:ℂ) d ×ˢ ball (0:Point) d) :
      u ∈ ball ((0:ℂ),(0:Point)) d := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact hu
  obtain ⟨r,hr,_,build⟩ := exp d B hd
  obtain ⟨χ,aχ,geo⟩ := build ℂ (ball (0:ℂ) d) Γ isOpen_ball
    (fun a b m u hu => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (region (inDomain hu)).1 a) b) m)
    (fun u hu a b m => (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ b).trans
      ((norm_le_pi_norm (Γ u) a).trans (region (inDomain hu)).2.le)))
  let o : ℂ × Point := (0,0)
  have inD : (0:ℂ) ∈ ball 0 d := mem_ball_self hd
  have mark := geo 0 inD
  obtain ⟨U,V,I,oU,inc,oV,image,_,left,right,aI⟩ := compactParameterInverse χ ({o} : Set (ℂ × Point))
    isCompact_singleton (Set.injOn_singleton _ o) (by
      rintro _ rfl
      exact aχ _ ⟨inD,mem_ball_self hr⟩) (by
      rintro _ rfl
      exact ⟨ContinuousLinearEquiv.refl ℂ Point,mark.2.1⟩)
  have u0 : o ∈ U := inc (mem_singleton o)
  have v0 : o ∈ V := image ⟨o,mem_singleton o,Prod.ext rfl mark.1⟩
  refine ⟨d,r,χ,I,U,V,hd,hr,oU,u0,oV,v0,aχ,aI,left,right,?_,?_⟩
  · have cp : ContinuousAt (fun e : ℂ => (e,(0:Point))) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ball_mem_nhds (0:ℂ) hd,cp.preimage_mem_nhds (oU.mem_nhds u0),
      cp.preimage_mem_nhds (oV.mem_nhds v0)] with e he hu hv
    have c0 := (geo e he).1
    have i0 : I (e,0) = 0 := by simpa only [c0] using left (e,0) hu
    have ai : AnalyticAt ℂ (fun x : Point => I (e,x)) 0 :=
      AnalyticAt.comp (g := I) (f := fun x : Point => (e,x)) (aI _ hv) (analyticAt_const.prod analyticAt_id)
    let D := fderiv ℂ (fun x : Point => I (e,x)) 0
    have hi : HasFDerivAt (fun x : Point => I (e,x)) D (χ (e,0)) := c0.symm ▸ ai.differentiableAt.hasFDerivAt
    have dc := hi.comp 0 (geo e he).2.1
    have localLeft : (fun x : Point => I (e,χ (e,x))) =ᶠ[𝓝 (0:Point)] id := by
      have pair : ContinuousAt (fun x : Point => (e,x)) 0 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [pair.preimage_mem_nhds (oU.mem_nhds hu)] with x hx
      exact left (e,x) hx
    have asId : HasFDerivAt (id : Point → Point) D 0 := by
      have dcomp : HasFDerivAt ((fun x : Point => I (e,x)) ∘ (fun z : Point => χ (e,z))) D 0 := by
        simpa only [ContinuousLinearMap.comp_id] using dc
      exact dcomp.congr_of_eventuallyEq localLeft.symm
    exact ⟨i0,(asId.unique (hasFDerivAt_id 0)) ▸ (show HasFDerivAt (fun x : Point => I (e,x)) D 0 from
      ai.differentiableAt.hasFDerivAt)⟩
  · intro e he
    obtain ⟨c0,der,radial⟩ := geo e he
    refine ⟨c0,der,complexODE (fun x => χ (e,x)) (fun x => Γ (e,x)) r ?_ ?_ ?_⟩
    · intro x hx
      exact AnalyticAt.comp (g := χ) (f := fun y : Point => (e,y)) (aχ _ ⟨he,hx⟩)
        (analyticAt_const.prod analyticAt_id)
    · intro a b m
      rw [c0]
      have atMark := (region (inDomain (show (e,(0:Point)) ∈ ball (0:ℂ) d ×ˢ ball (0:Point) d from
        ⟨he,mem_ball_self hd⟩))).1
      exact AnalyticAt.comp (g := fun u : ℂ × Point => Γ u a b m) (f := fun x : Point => (e,x))
        (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp atMark a) b) m)
        (analyticAt_const.prod analyticAt_id)
    · exact fun v hv => (radial v hv).2

end RawMetricNormalDevelopment

/-- Develop a nondegenerate analytic raw metric family with its actual connection (`rawMetricNormalDevelopment`). -/
theorem S_6_2_raw_metric_normal_development_v1
    (compactParameterInverse : T_6_2_compact_parameter_inverse)
    (exp : T_4_1_uniform_geodesic_flow)
    (complexODE : T_4_2_complex_geodesic_endpoint) :
    T_6_2_raw_metric_normal_development :=
  S_6_2_raw_metric_normal_development_v1.rawMetricNormalDevelopment compactParameterInverse exp complexODE

end ProjectiveTwistorEinsteinGerms.Cards
