module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_chosen_record_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_compact_comparison_parents_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



private theorem cov_calib (cal : T_8_1_contact_dual_calibration_v1) {ι : Type} [Fintype ι]
    {l : ℂ} {U : RayTuple ι} (h : IsRayObjectT l U) :
    ∃ V R, IsContactDualTranslation U V R ∧
      ∀ a b z i, r4Sees U 0 a b z i → r4Coord U 0 a b z i ∈ V i := by
  rcases U with ⟨u,o,φ,α,c,q,g,H,I,y,t⟩
  exact (cal.2.1 l ι inferInstance _ h).1

private theorem cov_rad {X : Type} [MetricSpace X] {x : X} {F : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, F y) : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ ball x r, F y := by
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [gt_mem_nhds hs] with r hr
  exact fun y hy => hsub (ball_subset_ball hr.le hy)

private theorem cov_select {X : Type} [MetricSpace X] {C : Set X} (hc : IsCompact C)
    (G : X → ℝ → Prop) (hg : ∀ o ∈ C, ∃ r > 0, G o r) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∃ (s : Finset C) (r : C → ℝ),
      (∀ x ∈ C, ∃ u ∈ s, ball x δ ⊆ ball u.val (r u)) ∧
      ∀ u ∈ s, δ < r u ∧ G u.val (r u) := by
  classical
  choose r hr hG using fun u : C => hg u.val u.property
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun u : C => ball u.val (r u)) (fun _ => isOpen_ball)
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  have hh : C ⊆ ⋃ u : s, ball u.val.val (r u.val) := by
    intro x hx
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨h,hv⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨u,h⟩,hv⟩
  obtain ⟨ε,hε,le⟩ := lebesgue_number_lemma_of_metric hc (fun _ => isOpen_ball) hh
  have low : ∀ᶠ δ : ℝ in 𝓝 0, ∀ u : s, δ < r u.val :=
    eventually_all.mpr fun u => gt_mem_nhds (hr u.val)
  filter_upwards [gt_mem_nhds hε, low] with δ hd hl
  refine ⟨s,r,?_,fun u hu => ⟨hl ⟨u,hu⟩,hG u⟩⟩
  intro x hx
  obtain ⟨u,hu⟩ := le x hx
  exact ⟨u.val,u.property,(ball_subset_ball hd.le).trans hu⟩

private theorem cov_same {k : ℕ} {p : GenerationParam k} {z : R4Z}
    (f g : R4Base k × R4Z → R4Y)
    (hf : AnalyticAt ℂ f ((p,0),z)) (hg : AnalyticAt ℂ g ((p,0),z))
    (he : ∀ᶠ q in 𝓝 p, ∀ᶠ v : MPt × R4Z in 𝓝 (0,z), f ((q,v.1),v.2) = g ((q,v.1),v.2)) :
    ∀ᶠ v in 𝓝 ((p,0),z), f v = g v := by
  have E : ∀ᶠ v : GenerationParam k × (MPt × R4Z) in 𝓝 (p, (0,z)),
      AnalyticAt ℂ f ((v.1,v.2.1),v.2.2) ∧ AnalyticAt ℂ g ((v.1,v.2.1),v.2.2) :=
    (show Tendsto (fun v : GenerationParam k × (MPt × R4Z) =>
        ((v.1,v.2.1),v.2.2)) (𝓝 (p,(0,z))) (𝓝 ((p,0),z)) from
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).continuousAt).eventually
        (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp E
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  have C : ContinuousAt (fun v : R4Base k × R4Z => (v.1.2,v.2)) ((p,0),z) :=
    (continuous_fst.snd.prodMk continuous_snd).continuousAt
  have A : ContinuousAt (fun v : R4Base k × R4Z => v.1.1) ((p,0),z) :=
    continuous_fst.fst.continuousAt
  filter_upwards [A.preimage_mem_nhds hU,A.preimage_mem_nhds he,
    C.preimage_mem_nhds (ball_mem_nhds (0,z) hr)] with v hv heq hp
  let m : MPt × R4Z → R4Base k × R4Z := fun u => ((v.1.1,u.1),u.2)
  have hm (u : MPt × R4Z) : AnalyticAt ℂ m u :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have a : AnalyticOnNhd ℂ (f ∘ m) (ball (0,z) r) :=
    fun u hu => (h (show (v.1.1,u) ∈ U ×ˢ V from ⟨hv,hrV hu⟩)).1.comp_of_eq (hm u) rfl
  have b : AnalyticOnNhd ℂ (g ∘ m) (ball (0,z) r) :=
    fun u hu => (h (show (v.1.1,u) ∈ U ×ˢ V from ⟨hv,hrV hu⟩)).2.comp_of_eq (hm u) rfl
  have he' : f ∘ m =ᶠ[𝓝 (0,z)] g ∘ m := heq
  exact a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected
    (mem_ball_self hr) he' hp

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
theorem S_8_1_compact_comparison_parents_v4_v1
    (pair : T_8_1_chosen_record_comparison_v4)
    (cal : T_8_1_contact_dual_calibration_v1) :
    T_8_1_compact_comparison_parents_v4 := by
  classical
  intro ι κ _ _ k Ω L S T hS hT aS aT H patch P Z hP hPO hZ C
  have localPatch (a b : Bool) (o : GenerationParam k × R4Z) (ho : o ∈ C) :
      ∃ r > 0, patch a b o r := by
    let p := o.1
    let z := o.2
    have hp : p ∈ Ω := hPO ho.1
    have hΩ := hS.1.mem_nhds hp
    obtain ⟨g,g',f,hf,hgg,hfibre,ha⟩ := pair S T hS hT p hp (aS p hp) (aT p hp)
      (eventually_of_mem hΩ H)
    let i := (r4Q (S p) 0 a b z).1
    have hi : r4Sees (S p) 0 a b z i :=
      (((hS.2.2.2 p hp).1.self_of_nhds) a b z a b z
        ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    let y := fun q => r4Coord (S q) 0 a b z i
    obtain ⟨c,e,w,j,F,K,d,u,hj,hF,hF0,hK,hK0,hd,hd0,hu,⟨K',hN,hNd,hNu,hnm,hmn⟩,hre,_⟩ :=
      ha a b z i hi
    let M := fun x : GenerationParam k × R4Y => (x.1,K x)
    let N := fun x : GenerationParam k × R4Y => (x.1,K' x)
    let l := (p,y p)
    let v₀ := ((p,(0 : MPt)),z)
    let left := fun v : R4Base k × R4Z => (v.1.1, r4Chart S a b i v)
    let right := fun v : R4Base k × R4Z => ((v.1.1,f v.1),F v)
    have hL : AnalyticAt ℂ left v₀ :=
      (analyticAt_fst.comp analyticAt_fst).prod ((hS.2.2.2 p hp).2 a b z i hi).2.1
    have hR : AnalyticAt ℂ right v₀ :=
      ((analyticAt_fst.comp analyticAt_fst).prod (hf.comp_of_eq
        (show AnalyticAt ℂ (@Prod.fst (R4Base k) R4Z) v₀ from analyticAt_fst) rfl)).prod hF
    have heR : right v₀ = ((p,0),w) := by
      exact Prod.ext (Prod.ext rfl hfibre.self_of_nhds.2.2.1.2.1) hF0
    have hnear := (hT.2.2.2 p hp).2 c e w j hj
    rw [← heR] at hnear
    have hsi : ∀ᶠ q in 𝓝 p, r4Sees (S q) 0 a b z i :=
      (show ContinuousAt (fun q : GenerationParam k => ((q,(0 : MPt)),z)) p from
        ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt).preimage_mem_nhds
          (((hS.2.2.2 p hp).2 a b z i hi).1)
    have HE : ∀ᶠ v in 𝓝 v₀, K (left v) = r4Chart T c e j (right v) := by
      apply cov_same (K ∘ left) (r4Chart T c e j ∘ right) (hK.comp_of_eq hL rfl)
        (hnear.2.1.comp_of_eq hR rfl)
      filter_upwards [hΩ, hfibre, hre, hsi] with q hq hqf hqr hsc
      obtain ⟨h,h₁,h₂⟩ := hqf.2.2.2
      obtain ⟨V,R,hV,hR₀⟩ := cov_calib cal (hS.2.2.1 q hq)
      obtain ⟨W,U,hW,hU⟩ := cov_calib cal (hT.2.2.1 q hq)
      obtain ⟨A,_,_,_,hY,hF₁⟩ := hqr h h₁ h₂ V W R U hV hW hR₀ hU
      have ha₁ : AnalyticAt ℂ (fun v : MPt × R4Z => r4Coord (S q) v.1 a b v.2 i) (0,z) :=
        ((hS.2.2.2 q hq).2 a b z i hsc).2.1.comp_of_eq
            (show AnalyticAt ℂ (fun v : MPt × R4Z => ((q,v.1),v.2)) (0,z) from
              (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl
      filter_upwards [hF₁, ha₁.continuousAt.preimage_mem_nhds hY] with v h₁' h₂'
      exact h₂'.1.symm.trans h₁'
    have dpos : 0 < ‖d l‖ / 2 := half_pos (norm_pos_iff.mpr hd0)
    have dbnd : ∀ᶠ x in 𝓝 l, ‖d l‖ / 2 < ‖d x‖ :=
      hd.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hd0)))
    obtain ⟨ρ,hρ,hfwd,hbwd⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (((cov_rad (hK.eventually_analyticAt.and
      (hd.eventually_analyticAt.and (hu.eventually_analyticAt.and (dbnd.and hnm))))).and
      (cov_rad (hN.eventually_analyticAt.and (hNd.eventually_analyticAt.and
        (hNu.eventually_analyticAt.and hmn))))).filter_mono
      nhdsWithin_le_nhds)).exists
    have hP₀ : ∀ᶠ v in 𝓝 v₀, left v ∈ ball l ρ :=
      hL.continuousAt.preimage_mem_nhds (ball_mem_nhds l hρ)
    have hD₀ : ∀ᶠ v in 𝓝 v₀, r4Sees (T v.1.1) (f v.1) c e (F v) j :=
      hR.continuousAt.preimage_mem_nhds hnear.1
    have hg : ∀ᶠ t : R4Base k in 𝓝 (p,0), ∀ m n,
        AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 m n) t ∧
        AnalyticAt ℂ (fun t : R4Base k => g' t.1 t.2 m n) t :=
      eventually_all.mpr fun m => eventually_all.mpr fun n =>
        (hgg m n).1.eventually_analyticAt.and (hgg m n).2.eventually_analyticAt
    have goal : ∀ᶠ r : ℝ in 𝓝 0, patch a b o r := by
      filter_upwards [gt_mem_nhds hρ,gt_mem_nhds dpos,cov_rad hf.eventually_analyticAt,
        cov_rad hg,cov_rad (hfibre.and hre),cov_rad (show ∀ᶠ q in 𝓝 p, q ∈ Ω from hΩ),
        cov_rad (((hS.2.2.2 p hp).2 a b z i hi).1.and
          (hD₀.and (hF.eventually_analyticAt.and (hP₀.and HE))))] with r hr hdr hfr hgr hq hqo hv
      refine ⟨ρ,i,c,e,w,j,g,g',f,F,K,K',d,u,hr,hi,hj,hF0,hK0,hfr,?_,?_,hbwd,?_,hv⟩
      · exact fun m n => ⟨fun t ht => (hgr t ht m n).1,fun t ht => (hgr t ht m n).2⟩
      · intro x hx
        obtain ⟨a₁,a₂,a₃,bb,e₁,_,e₂⟩ := hfwd x hx
        exact ⟨a₁,a₂,a₃,e₁,hdr.trans bb,e₂⟩
      intro q hball
      have hqΩ := hqo q hball
      obtain ⟨⟨a₁,a₂,a₃,h,hh,hf₁⟩,H'⟩ := hq q hball
      obtain ⟨V,R,hV,hVR⟩ := cov_calib cal (hS.2.2.1 q hqΩ)
      obtain ⟨W,U,hW,hWU⟩ := cov_calib cal (hT.2.2.1 q hqΩ)
      obtain ⟨A,ac,ay,at₁,ay₁,_⟩ := H' h hh hf₁ V W R U hV hW hVR hWU
      exact ⟨hqΩ,a₁,a₂,a₃,h,V,W,R,U,hh,hf₁,hV,hW,hVR,hWU,A,ac,ay,at₁,ay₁⟩
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (goal.filter_mono nhdsWithin_le_nhds)).exists
  have goal := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    cov_select (show IsCompact C from hP.prod hZ) (patch a b) (localPatch a b)
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (goal.filter_mono nhdsWithin_le_nhds)).exists

end ProjectiveTwistorEinsteinGerms.Cards
end
