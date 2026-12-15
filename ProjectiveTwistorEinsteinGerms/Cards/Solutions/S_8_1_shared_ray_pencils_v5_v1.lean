module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_shared_ray_pencils_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_chosen_record_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology Matrix

-- Local compactness and uniqueness arguments from the rooted parent proof.
private theorem pencil_calib (cal : T_8_1_contact_dual_calibration_v1) {ι : Type} [Fintype ι]
    {l : ℂ} {U : RayTuple ι} (h : IsRayObjectT l U) :
    ∃ V R, IsContactDualTranslation U V R ∧
      ∀ a b z i, r4Sees U 0 a b z i → r4Coord U 0 a b z i ∈ V i := by
  rcases U with ⟨u,o,φ,α,c,q,g,H,I,y,t⟩
  exact (cal.2.1 l ι inferInstance _ h).1

private theorem pencil_rad {X : Type} [MetricSpace X] {x : X} {F : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, F y) : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ ball x r, F y := by
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [gt_mem_nhds hs] with r hr
  exact fun y hy => hsub (ball_subset_ball hr.le hy)

private theorem pencil_select {X : Type} [MetricSpace X] {C : Set X} (hc : IsCompact C)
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

private theorem pencil_same {k : ℕ} {p : GenerationParam k} {z : R4Z}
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

variable {k : ℕ} {ι κ A : Type}

private abbrev PSpace (k : ℕ) := GenerationParam k × R4Y

private def pencilDomain (l : PSpace k) (M N : PSpace k → PSpace k)
    (d u : PSpace k → ℂ) (η : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 l, AnalyticAt ℂ M x ∧ AnalyticAt ℂ d x ∧ AnalyticAt ℂ u x ∧ η < ‖d x‖ ∧
    N (M x) = x ∧ AnalyticAt ℂ N (M x) ∧ ∀ᶠ y in 𝓝 (M x), M (N y) = y

private theorem pencil_domain {l : PSpace k} {M N : PSpace k → PSpace k}
    {d u : PSpace k → ℂ} (hm : AnalyticAt ℂ M l) (hd : AnalyticAt ℂ d l)
    (h0 : d l ≠ 0) (hu : AnalyticAt ℂ u l) (hn : AnalyticAt ℂ N (M l))
    (hnm : ∀ᶠ x in 𝓝 l, N (M x) = x) (hmn : ∀ᶠ y in 𝓝 (M l), M (N y) = y) :
    pencilDomain l M N d u (‖d l‖ / 2) := by
  have dbnd : ∀ᶠ x in 𝓝 l, ‖d l‖ / 2 < ‖d x‖ :=
    hd.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h0)))
  filter_upwards [hm.eventually_analyticAt,hd.eventually_analyticAt,hu.eventually_analyticAt,
    dbnd, hnm, hm.continuousAt.eventually hn.eventually_analyticAt,
    hm.continuousAt.eventually hmn.eventually_nhds] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

set_option maxHeartbeats 1600000 in
/-- A single leg with the initial ray chart prescribed. Keep the comparison
valid for every saturated initial calibration until all legs have been chosen. -/
private theorem pencil_leg [Fintype ι] [Fintype κ]
    (pair : T_8_1_chosen_record_comparison_v4) (cal : T_8_1_contact_dual_calibration_v1)
    {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι) (T : GenerationParam k → RayTuple κ)
    (hS : IsIndependentRayFamilyV4 Ω L S) (hT : IsIndependentRayFamilyV4 Ω L T)
    (p : GenerationParam k) (hp : p ∈ Ω)
    (aS : ∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z))
    (aT : ∀ a b z i, r4Sees (T p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (T w.1.1) i (r4Chart T a b i w)) ((p,0),z))
    (H : ∀ q ∈ Ω, (∃ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h) ∨
      ∃ g g', RayRecoversT (S q) g ∧ RayRecoversT (T q) g' ∧
        germPlusRecord (L q) g = germPlusRecord (L q) g' ∧
        germMinusRecord (L q) g = germMinusRecord (L q) g')
    (a b : Bool) (z : R4Z) (i : ι) (hi : r4Sees (S p) 0 a b z i) :
    ∃ (c e : Bool) (j : κ) (f : R4Base k → MPt) (F : R4Base k × R4Z → R4Z)
      (K K' : PSpace k → R4Y) (d u : PSpace k → ℂ),
      let y := fun q => r4Coord (S q) 0 a b z i
      let l := (p,y p)
      let M := fun x : PSpace k => (x.1,K x)
      let N := fun x : PSpace k => (x.1,K' x)
      0 < ‖d l‖ / 2 ∧ pencilDomain l M N d u (‖d l‖ / 2) ∧ AnalyticAt ℂ f (p,0) ∧
      (∀ᶠ v in 𝓝 ((p,(0 : MPt)),z),
        r4Sees (T v.1.1) (f v.1) c e (F v) j ∧ AnalyticAt ℂ F v ∧
        K (v.1.1,r4Chart S a b i v) = r4Coord (T v.1.1) (f v.1) c e (F v) j) ∧
      ∀ᶠ q in 𝓝 p, ∀ V R, IsContactDualTranslation (S q) V R →
        (∀ a b z i, r4Sees (S q) 0 a b z i → r4Coord (S q) 0 a b z i ∈ V i) →
        ∃ W U, ∃ (h : RayHom ι κ) (P : P81SourceComparison),
          IsRayComparisonT (S q) (T q) h ∧
          h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
          IsContactDualTranslation (T q) W U ∧
          P.IsContactAffine (r4Alpha (S q) i) (r4Alpha (T q) j) ∧
          (∃ i' j' X Y Z, IsCalibratedChartTransition (S q) V R i i' X ∧
            IsProp81ChartComparison (S q) (T q) V R W U h i' j' Y ∧
            IsCalibratedChartTransition (T q) W U j j' Z ∧ P = (X.comp Y).comp Z.inverse) ∧
          ∀ᶠ w in 𝓝 (y q), w ∈ P.ray.source ∧ P.ray w = K (q,w) ∧
            P.unit w = d (q,w) ∧ P.shift w = u (q,w) := by
  have hΩ := hS.1.mem_nhds hp
  obtain ⟨g,g',f,hf,_,hfibre,ha⟩ := pair S T hS hT p hp aS aT (eventually_of_mem hΩ H)
  let y := fun q => r4Coord (S q) 0 a b z i
  obtain ⟨c,e,w,j,F,K,d,u,hj,hF,hF0,hK,_,hd,hd0,hu,⟨K',hN,_,_,hnm,hmn⟩,hre,_⟩ :=
    ha a b z i hi
  let M := fun x : PSpace k => (x.1,K x)
  let N := fun x : PSpace k => (x.1,K' x)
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
    apply pencil_same (K ∘ left) (r4Chart T c e j ∘ right) (hK.comp_of_eq hL rfl)
      (hnear.2.1.comp_of_eq hR rfl)
    filter_upwards [hΩ, hfibre, hre, hsi] with q hq hqf hqr hsc
    obtain ⟨h,h₁,h₂⟩ := hqf.2.2.2
    obtain ⟨V,R,hV,hR₀⟩ := pencil_calib cal (hS.2.2.1 q hq)
    obtain ⟨W,U,hW,hU⟩ := pencil_calib cal (hT.2.2.1 q hq)
    obtain ⟨A,_,_,_,hY,hF₁⟩ := hqr h h₁ h₂ V W R U hV hW hR₀ hU
    have ha₁ : AnalyticAt ℂ (fun v : MPt × R4Z => r4Coord (S q) v.1 a b v.2 i) (0,z) :=
      ((hS.2.2.2 q hq).2 a b z i hsc).2.1.comp_of_eq
          (show AnalyticAt ℂ (fun v : MPt × R4Z => ((q,v.1),v.2)) (0,z) from
            (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl
    filter_upwards [hF₁, ha₁.continuousAt.preimage_mem_nhds hY] with v h₁' h₂'
    exact h₂'.1.symm.trans h₁'
  refine ⟨c,e,j,f,F,K,K',d,u,half_pos (norm_pos_iff.mpr hd0),?_,hf,?_,?_⟩
  · have hm : AnalyticAt ℂ M l := analyticAt_fst.prod hK
    exact pencil_domain (N := N) hm hd hd0 hu hN (hnm.mono fun _ h => h.1)
      (hmn.mono fun _ h => h.1)
  · exact (hR.continuousAt.eventually hnear.1).and (hF.eventually_analyticAt.and HE)
  · filter_upwards [hΩ,hfibre,hre] with q hq hqf hqr V R hv hr
    obtain ⟨h,h₁,h₂⟩ := hqf.2.2.2
    obtain ⟨W,U,hW,hU⟩ := pencil_calib cal (hT.2.2.1 q hq)
    obtain ⟨P,ac,ay,at₁,ay₁,_⟩ := hqr h h₁ h₂ V W R U hv hW hr hU
    exact ⟨W,U,h,P,h₁,h₂,hW,ac,at₁,
      (show ∀ᶠ w in 𝓝 (y q), w ∈ P.ray.source from P.ray.open_source.mem_nhds ay).and ay₁⟩

private abbrev pencilF (M : PSpace k → PSpace k) (d u : PSpace k → ℂ)
    (v : PSpace k × R4Z) :=
  (M v.1,((d v.1)⁻¹ * v.2.1 + u v.1 * v.2.2,v.2.2))

private abbrev pencilR (N : PSpace k → PSpace k) (d u : PSpace k → ℂ)
    (v : PSpace k × R4Z) :=
  (N v.1,(d (N v.1) * (v.2.1 - u (N v.1) * v.2.2),v.2.2))

private theorem pencil_iso {D : Set (PSpace k)} (hD : IsOpen D)
    {M N : PSpace k → PSpace k} {d u : PSpace k → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ D, AnalyticAt ℂ M x ∧ AnalyticAt ℂ d x ∧ AnalyticAt ℂ u x ∧ r < ‖d x‖ ∧
      N (M x) = x ∧ AnalyticAt ℂ N (M x) ∧ ∀ᶠ y in 𝓝 (M x), M (N y) = y) :
    IsOpen (M '' D) ∧
    (∀ x ∈ D, AnalyticAt ℂ M x ∧ AnalyticAt ℂ d x ∧ AnalyticAt ℂ u x ∧ r < ‖d x‖ ∧
      N (M x) = x ∧ ∀ v, AnalyticAt ℂ (pencilF M d u) (x,v) ∧
        pencilR N d u (pencilF M d u (x,v)) = (x,v)) ∧
    ∀ x ∈ M '' D, AnalyticAt ℂ N x ∧ N x ∈ D ∧ M (N x) = x ∧
      ∀ v, AnalyticAt ℂ (pencilR N d u) (x,v) ∧ pencilF M d u (pencilR N d u (x,v)) = (x,v) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,_,_,_,hnm,hn,hmn⟩ := hd x hx
    have h₁ : N (M x) ∈ D := by rw [hnm]; exact hx
    filter_upwards [hn.continuousAt.preimage_mem_nhds (hD.mem_nhds h₁),hmn] with y hy he
    exact ⟨N y,hy,he⟩
  · intro x hx
    obtain ⟨hm,h₁,h₂,h₃,hnm,_⟩ := hd x hx
    have d0 := norm_pos_iff.mp (hr.trans h₃)
    refine ⟨hm,h₁,h₂,h₃,hnm,fun v => ⟨?_,?_⟩⟩
    · have hfst : AnalyticAt ℂ (@Prod.fst (PSpace k) R4Z) (x,v) := analyticAt_fst
      have hₓ : AnalyticAt ℂ (fun v : PSpace k × R4Z => v.2.1) (x,v) :=
        analyticAt_fst.comp analyticAt_snd
      have hᵧ : AnalyticAt ℂ (fun v : PSpace k × R4Z => v.2.2) (x,v) :=
        analyticAt_snd.comp analyticAt_snd
      exact (hm.comp_of_eq hfst rfl).prod
        (((((h₁.inv d0).comp_of_eq hfst rfl).fun_mul hₓ).fun_add
          ((h₂.comp_of_eq hfst rfl).fun_mul hᵧ)).prod hᵧ)
    · simp only [pencilR,hnm,add_sub_cancel_right,mul_inv_cancel_left₀ d0]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,h₁,h₂,h₃,hnm,hn,_⟩ := hd x hx
    have d0 := norm_pos_iff.mp (hr.trans h₃)
    refine ⟨hn,by rw [hnm]; exact hx,by rw [hnm],fun v => ⟨?_,?_⟩⟩
    · have hfst : AnalyticAt ℂ (@Prod.fst (PSpace k) R4Z) (M x,v) := analyticAt_fst
      have hₓ : AnalyticAt ℂ (fun v : PSpace k × R4Z => v.2.1) (M x,v) :=
        analyticAt_fst.comp analyticAt_snd
      have hᵧ : AnalyticAt ℂ (fun v : PSpace k × R4Z => v.2.2) (M x,v) :=
        analyticAt_snd.comp analyticAt_snd
      have hN := hn.comp_of_eq hfst rfl
      exact hN.prod (((h₁.comp_of_eq hN hnm).fun_mul
        (hₓ.fun_sub ((h₂.comp_of_eq hN hnm).fun_mul hᵧ))).prod hᵧ)
    · simp only [pencilF,hnm,inv_mul_cancel_left₀ d0, sub_add_cancel]

private theorem pencil_coeff {a b c x y z t v : ℂ} (hb : b ≠ 0) :
    c * a⁻¹ = c * b⁻¹ * (b * a⁻¹) ∧
    z - c⁻¹ * a * x = (c * b⁻¹)⁻¹ * (y - b⁻¹ * a * x) + (z - c⁻¹ * b * y) ∧
    b⁻¹ * (a * (t - x * v)) + y * v = (b * a⁻¹)⁻¹ * t + (y - b⁻¹ * a * x) * v := by
  simp only [mul_inv_rev,inv_inv]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc, mul_assoc c, inv_mul_cancel₀ hb, mul_one]
  · field_simp
    ring
  · ring

set_option maxHeartbeats 1300000 in
private theorem pencil_between {D : Set (PSpace k)}
    {M N : A → PSpace k → PSpace k} {d u : A → PSpace k → ℂ}
    {r : ℝ} (hr : 0 < r)
    (iso : ∀ e, (∀ x ∈ D, AnalyticAt ℂ (M e) x ∧ AnalyticAt ℂ (d e) x ∧
          AnalyticAt ℂ (u e) x ∧ r < ‖d e x‖ ∧ N e (M e x) = x ∧
          ∀ v, AnalyticAt ℂ (pencilF (M e) (d e) (u e)) (x,v) ∧
            pencilR (N e) (d e) (u e) (pencilF (M e) (d e) (u e) (x,v)) = (x,v)) ∧
        ∀ x ∈ M e '' D, AnalyticAt ℂ (N e) x ∧ N e x ∈ D ∧ M e (N e x) = x ∧
          ∀ v, AnalyticAt ℂ (pencilR (N e) (d e) (u e)) (x,v) ∧
            pencilF (M e) (d e) (u e) (pencilR (N e) (d e) (u e) (x,v)) = (x,v)) :
    let G := fun e => pencilF (M e) (d e) (u e)
    let H := fun e => pencilR (N e) (d e) (u e)
    let C := fun e t => G t ∘ H e
    let B := fun e t => M t ∘ N e
    let m := fun e t x => d t (N e x) * (d e (N e x))⁻¹
    let s := fun e t x => u t (N e x) - (d t (N e x))⁻¹ * d e (N e x) * u e (N e x)
    ∀ e t g, ∀ x ∈ M e '' D, B e t x ∈ M t '' D ∧ AnalyticAt ℂ (B e t) x ∧
        AnalyticAt ℂ (m e t) x ∧ AnalyticAt ℂ (s e t) x ∧ m e t x ≠ 0 ∧
        B t g (B e t x) = B e g x ∧
        m e g x = m t g (B e t x) * m e t x ∧
        s e g x = (m t g (B e t x))⁻¹ * s e t x + s t g (B e t x) ∧
        ∀ v, AnalyticAt ℂ (C e t) (x,v) ∧
          C e t (x,v) = (B e t x,((m e t x)⁻¹ * v.1 + s e t x * v.2,v.2)) ∧
          C e e (x,v) = (x,v) ∧ C t e (C e t (x,v)) = (x,v) ∧
          C t g (C e t (x,v)) = C e g (x,v) := by
  intro G H C B m s e t g x hx
  obtain ⟨hN,hnx,_,hinv⟩ := (iso e).2 x hx
  have leg (i : A) := (iso i).1 (N e x) hnx
  have unit (i : A) : d i (N e x) ≠ 0 := norm_pos_iff.mp (hr.trans (leg i).2.2.2.1)
  have dm (i : A) := (leg i).2.1.comp hN
  have du (i : A) := (leg i).2.2.1.comp hN
  have he : N t (B e t x) = N e x := (leg t).2.2.2.2.1
  have hf (z w : ℂ) := pencil_coeff (x := u e (N e x)) (y := u t (N e x))
    (z := u g (N e x)) (t := z) (v := w) (a := d e (N e x)) (c := d g (N e x)) (unit t)
  refine ⟨⟨N e x,hnx,rfl⟩,(leg t).1.comp hN,?_,?_,mul_ne_zero (unit t) (inv_ne_zero (unit e)),
    congrArg (M g) he,?_,?_,?_⟩
  · exact (dm t).fun_mul ((dm e).inv (unit e))
  · exact (du t).fun_sub ((((dm t).inv (unit t)).fun_mul (dm e)).fun_mul (du e))
  · unfold m
    rw [he]
    exact (hf 0 0).1
  · unfold s m
    rw [he]
    exact (hf 0 0).2.1
  · intro v
    have hcomp : H t (G t (H e (x,v))) = H e (x,v) :=
      ((leg t).2.2.2.2.2 (H e (x,v)).2).2
    have hreturn : G e (H e (x,v)) = (x,v) := (hinv v).2
    refine ⟨((leg t).2.2.2.2.2 (H e (x,v)).2).1.comp_of_eq (hinv v).1 rfl,?_,hreturn,?_,?_⟩
    · exact Prod.ext rfl (Prod.ext (hf v.1 v.2).2.2 rfl)
    · exact (congrArg (G e) hcomp).trans hreturn
    · exact congrArg (G g) hcomp

private theorem pencil_trace {P : A → P81SourceComparison} {w : R4Y}
    {K : A → PSpace k → R4Y} {d u : A → PSpace k → ℂ} {q : GenerationParam k}
    (h : ∀ e, w ∈ (P e).ray.source ∧ (P e).ray w = K e (q,w) ∧
      (P e).unit w = d e (q,w) ∧ (P e).shift w = u e (q,w)) (e t : A) :
    let A' := (P e).inverse.comp (P t)
    let x := K e (q,w)
    x ∈ A'.ray.source ∧ A'.ray x = K t (q,w) ∧
      A'.unit x = d t (q,w) * (d e (q,w))⁻¹ ∧
      A'.shift x = u t (q,w) - (d t (q,w))⁻¹ * d e (q,w) * u e (q,w) := by
  intro A' x
  obtain ⟨he,ek,ed,eu⟩ := h e
  obtain ⟨ht,tk,td,tu⟩ := h t
  have hx : x ∈ (P e).ray.target := by
    change K e (q,w) ∈ (P e).ray.target
    rw [← ek]
    exact (P e).ray.map_source he
  have hw : (P e).ray.symm x = w := by
    change (P e).ray.symm (K e (q,w)) = w
    rw [← ek, (P e).ray.left_inv he]
  change (x ∈ (P e).ray.target ∧ (P e).ray.symm x ∈ (P t).ray.source) ∧
    (P t).ray ((P e).ray.symm x) = _ ∧
    (P t).unit ((P e).ray.symm x) * ((P e).unit ((P e).ray.symm x))⁻¹ = _ ∧
    ((P t).unit ((P e).ray.symm x))⁻¹ *
        (-((P e).unit ((P e).ray.symm x) * (P e).shift ((P e).ray.symm x))) +
      (P t).shift ((P e).ray.symm x) = _
  rw [hw,tk,td,tu,ed,eu]
  exact ⟨⟨hx,ht⟩,rfl,rfl,by ring⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
/-- Use a common source chart before choosing legs, intersect the finitely
many open conditions, and only then make the pointwise source calibration.
The map from e to t is the forward map to t after the inverse from e. -/
theorem S_8_1_shared_ray_pencils_v5_v1 (pair : T_8_1_chosen_record_comparison_v4)
    (cal : T_8_1_contact_dual_calibration_v1) : T_8_1_shared_ray_pencils_v5 := by
  classical
  intro ι A _ _ κ _ k Ω L S T hS hT aS aT H patch P Z hP hPO hZ C
  have localPatch (a b : Bool) (o : GenerationParam k × R4Z) (ho : o ∈ C) :
      ∃ r > 0, patch a b o r := by
    let p := o.1
    let z := o.2
    have hp : p ∈ Ω := hPO ho.1
    let i := (r4Q (S p) 0 a b z).1
    have hi : r4Sees (S p) 0 a b z i :=
      (((hS.2.2.2 p hp).1.self_of_nhds) a b z a b z
        ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    choose c b' j f F K K' d u leg using fun e =>
      pencil_leg pair cal S (T e) hS (hT e) p hp (aS p hp) (aT e p hp) (H e) a b z i hi
    let y := fun q => r4Coord (S q) 0 a b z i
    let l := (p,y p)
    let M := fun e (x : PSpace k) => (x.1,K e x)
    let N := fun e (x : PSpace k) => (x.1,K' e x)
    let v₀ := ((p,(0 : MPt)),z)
    let left := fun v : R4Base k × R4Z => (v.1.1, r4Chart S a b i v)
    have hL : AnalyticAt ℂ left v₀ :=
      (analyticAt_fst.comp analyticAt_fst).prod ((hS.2.2.2 p hp).2 a b z i hi).2.1
    have hfront := eventually_all.mpr fun e => pencil_rad (show
        ∀ᶠ x in 𝓝 l, AnalyticAt ℂ (M e) x ∧ AnalyticAt ℂ (d e) x ∧ AnalyticAt ℂ (u e) x ∧
        ‖d e l‖ / 2 < ‖d e x‖ ∧ N e (M e x) = x ∧ AnalyticAt ℂ (N e) (M e x) ∧
        ∀ᶠ y in 𝓝 (M e x), M e (N e y) = y from (leg e).2.1)
    obtain ⟨ρ,hρ,hfront'⟩ :=
      ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
        (hfront.filter_mono nhdsWithin_le_nhds)).exists
    let D := ball l ρ
    have hD : D ∈ 𝓝 l := ball_mem_nhds _ hρ
    have leftD : ∀ᶠ v in 𝓝 v₀, left v ∈ D := hL.continuousAt.preimage_mem_nhds hD
    have hqd : ∀ᶠ q in 𝓝 p, (q,y q) ∈ D :=
      (show ContinuousAt (fun q : GenerationParam k => ((q,(0 : MPt)),z)) p from
        ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt).preimage_mem_nhds
          leftD
    have hsmall := eventually_all.mpr fun e =>
      (gt_mem_nhds (leg e).1).and ((pencil_rad (leg e).2.2.1.eventually_analyticAt).and
        ((pencil_rad (leg e).2.2.2.1).and (pencil_rad (leg e).2.2.2.2)))
    have hbase := pencil_rad (show ∀ᶠ q in 𝓝 p, q ∈ Ω ∧ (q,y q) ∈ D from
      (show ∀ᶠ q in 𝓝 p, q ∈ Ω from hS.1.mem_nhds hp).and hqd)
    have hva := pencil_rad (((hS.2.2.2 p hp).2 a b z i hi).1.and leftD)
    obtain ⟨r,hr,hrρ,hs,hb,hv⟩ :=
      ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
        (((gt_mem_nhds hρ).and (hsmall.and (hbase.and hva))).filter_mono nhdsWithin_le_nhds)).exists
    have iso (e : A) := pencil_iso (M := M e) (N := N e) (d := d e) (u := u e)
      (D := D) isOpen_ball hr (by
        intro x hx
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hfront' e x hx
        exact ⟨h₁,h₂,h₃,(hs e).1.trans h₄,h₅⟩)
    refine ⟨r,hr,ρ,i,c,b',j,f,F,K,K',d,u,hrρ,hi,?_,?_,?_,?_⟩
    · exact fun e => ⟨(iso e).1,⟨l,mem_ball_self hρ,rfl⟩,(hs e).2.1,(iso e).2⟩
    · exact pencil_between (M := M) (N := N) (d := d) (u := u) (D := D) hr
        (fun e => (iso e).2)
    · intro v hv'
      exact ⟨(hv v hv').1,(hv v hv').2,fun e => (hs e).2.2.1 v hv'⟩
    · intro q hq
      obtain ⟨hqΩ,hqy⟩ := hb q hq
      obtain ⟨V,R,hV,hR⟩ := pencil_calib cal (hS.2.2.1 q hqΩ)
      choose W U h A' hA using fun e => (hs e).2.2.2 q hq V R hV hR
      refine ⟨hqΩ,hqy,V,R,W,U,h,A',hV,?_,?_⟩
      · intro e
        obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hA e
        exact ⟨h₁,h₂,h₃,h₄,h₅⟩
      · have ha := eventually_all.mpr fun e => (hA e).2.2.2.2.2
        have hh : ∀ᶠ w in 𝓝 (y q), (q,w) ∈ D :=
          (show ContinuousAt (fun w : R4Y => (q,w)) (y q) from
            (continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
              (isOpen_ball.mem_nhds hqy)
        filter_upwards [hh,ha] with w hw hw'
        refine ⟨hw,fun e => ?_⟩
        obtain ⟨he,ek,ed,eu⟩ := hw' e
        refine ⟨he,ek,ed,eu,fun t => ?_⟩
        have hnm := (hfront' e (q,w) hw).2.2.2.2.1
        change (q,K' e (q,K e (q,w))) = (q,w) at hnm
        dsimp only [Function.comp_apply]
        rw [hnm]
        exact pencil_trace (q := q) (w := w) (K := K) (d := d) (u := u) (P := A') hw' e t
  have goal := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    pencil_select (show IsCompact C from hP.prod hZ) (patch a b) (localPatch a b)
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (goal.filter_mono nhdsWithin_le_nhds)).exists

end ProjectiveTwistorEinsteinGerms.Cards
end
