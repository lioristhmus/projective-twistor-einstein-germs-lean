module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_shared_ray_pencils_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_short_ray_comparison_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_optical_columns_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_incident_clock_transport_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_clock_fibres_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology Matrix

-- Local compactness and uniqueness arguments from the rooted parent proof.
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

variable {A : Type} [Fintype A] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem optRoot {z : ℂ} (hn : z ≠ 0) : ∃ b : ℂ, b ^ 2 * z = 1 := by
  refine ⟨z⁻¹ ^ ((2 : ℂ)⁻¹),?_⟩
  have h : (z⁻¹ ^ ((2 : ℂ)⁻¹)) ^ 2 = z⁻¹ := by
    simpa only [Nat.cast_ofNat] using (Complex.cpow_nat_inv_pow (z⁻¹) (n := 2) (by decide))
  rw [h,inv_mul_cancel₀ hn]

omit [Fintype A] in
private theorem opticalRatios {S : A → ℂ} (hn : ∀ e, S e ≠ 0) (e f g : A) (s : ℂ) :
    S f / S e * (S e * s) = S f * s ∧ S g / S e = S g / S f * (S f / S e) := by
  have he := hn e
  have hf := hn f
  constructor <;> field_simp

-- At the evaluated point the second homogeneous component in the
-- parallel basis vanishes identically, even after truncation. Hence
-- no analytic choice of a moving spin frame is needed for this kernel.
private def evaluatedV6 (τ σ : E × ℂ → ℂ) (x : E × ℂ) : Prop :=
    IsJointOpticalFrameV6 τ σ x ∧
    ∀ (N : ℕ) (a : ℂ → E × ℂ), AnalyticAt ℂ a 0 → a 0 = x →
      let j := fun h : E × ℂ → ℂ => jetTrunc N (h ∘ a)
      let y := fun z => σ z * τ z
      IsUnit (j σ) ∧ j y - j τ * j σ = 0 ∧
      ∀ μ : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra N),
        j4PencilKer μ (j σ) (j y - j τ * j σ) = j4PointPlaneOver (Amplitude.JetAlgebra N)

private theorem unitPlaneV6 (j4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    {v : R} (hv : IsUnit v) (μ : Matrix (Fin 2) (Fin 2) R) :
    j4PencilKer μ v 0 = j4PointPlaneOver R := by
  let e : Fin 2 → R := ![1,0]
  let w : Fin 2 → R := ![0,1]
  have hp := j4.2.2.2.1.2.1 R e w e w (Or.inl isUnit_one)
    (by simp [dotProduct,Fin.sum_univ_two,e,w])
    (by simp [dotProduct,Fin.sum_univ_two,w])
    (by simp [Matrix.det_fin_two,e,w])
  have h : j4PencilKer (j4Outer2 e w) v 0 = j4PencilKer (j4Outer2 e w) 1 0 := by
    apply (hp.2.2.2.2.2.1 _ _ _ _ (Or.inl hv) (Or.inl isUnit_one)).mpr
    obtain ⟨u,rfl⟩ := hv
    exact ⟨u⁻¹,by simp,by simp⟩
  have he : j4PencilKer μ v 0 = j4PencilKer (j4Outer2 e w) v 0 := by
    simp only [j4PencilKer,j4PencilMat,zero_smul]
  exact he.trans (h.trans hp.2.1)

private theorem evalAtV6 (j4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    {τ σ : E × ℂ → ℂ} {x : E × ℂ} (h : IsJointOpticalFrameV6 τ σ x) :
    evaluatedV6 τ σ x := by
  refine ⟨h,?_⟩
  intro N a ha hx j y
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fin⟩ := h
  obtain ⟨unit,_,_,eq,_⟩ := (fin N).2.2 a ha hx
  have hz : j y - j τ * j σ = 0 := sub_eq_zero.mpr (eq.trans (mul_comm _ _))
  refine ⟨unit,hz,?_⟩
  intro μ
  rw [hz]
  exact unitPlaneV6 j4 unit μ

private theorem optChange (j4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (root : T_d_1_marked_density_frame_comparison)
    {o : E × ℂ} {T₀ σ : E × ℂ → ℂ} {d₀ u₀ : A → E → ℂ}
    (hd : ∀ e, AnalyticAt ℂ (d₀ e) o.1 ∧ d₀ e o.1 ≠ 0 ∧ AnalyticAt ℂ (u₀ e) o.1)
    (trans : ∀ (d u r : E → ℂ), AnalyticAt ℂ d o.1 → AnalyticAt ℂ u o.1 →
        AnalyticAt ℂ r o.1 → d o.1 ≠ 0 → (∀ᶠ q in 𝓝 o.1, r q ^ 2 = d q) →
        let τ' := fun z : E × ℂ => (d z.1)⁻¹ * T₀ z + u z.1
        let σ' := fun z : E × ℂ => r z.1 * σ z
        ∀ᶠ z in 𝓝 o, IsJointOpticalFrameV6 τ' σ' z ∧
          d z.1 * opticalDtV6 τ' z = opticalDtV6 T₀ z ∧
          σ' z * τ' z = (r z.1)⁻¹ * (σ z * T₀ z) + (r z.1 * u z.1) * σ z) :
    let T₁ := fun e (x : E × ℂ) => (d₀ e x.1)⁻¹ * T₀ x + u₀ e x.1
    ∀ b : A → ℂ, (∀ e, b e ^ 2 = d₀ e o.1) →
    ∃ r₀ : A → E → ℂ, (∀ e, r₀ e o.1 = b e) ∧
    ∀ᶠ m in 𝓝 o, ∀ e,
      let σ' := fun x : E × ℂ => r₀ e x.1 * σ x
      AnalyticAt ℂ (r₀ e) m.1 ∧ r₀ e m.1 ≠ 0 ∧ r₀ e m.1 ^ 2 = d₀ e m.1 ∧
      evaluatedV6 (T₁ e) σ' m ∧
      d₀ e m.1 * opticalDtV6 (T₁ e) m = opticalDtV6 T₀ m ∧
      σ' m * T₁ e m = (r₀ e m.1)⁻¹ * (σ m * T₀ m) +
        (r₀ e m.1 * u₀ e m.1) * σ m ∧
      ∀ f g, (r₀ f m.1 / r₀ e m.1) * σ' m = r₀ f m.1 * σ m ∧
        r₀ g m.1 / r₀ e m.1 = r₀ g m.1 / r₀ f m.1 * (r₀ f m.1 / r₀ e m.1) := by
  intro T₁ b hb
  have h (e : A) : ∃ r : E → ℂ, AnalyticAt ℂ r o.1 ∧ r o.1 = b e ∧
      ∀ᶠ m in 𝓝 o.1, r m ≠ 0 ∧ r m ^ 2 = d₀ e m := by
    have hn : b e ≠ 0 := fun h => (hd e).2.1 (by rw [← hb e,h,zero_pow (by decide : 2 ≠ 0)])
    obtain ⟨r,h₁,h₂,h₃,_⟩ := root o.1 (d₀ e) (fun _ => 1) (b e)
      (hd e).1 analyticAt_const one_ne_zero hn (by rw [mul_one,hb])
    exact ⟨r,h₁,h₂,by simpa only [mul_one] using h₃⟩
  choose r₀ hr he hh using h
  have good := eventually_all.mpr fun e => (hr e).eventually_analyticAt.and (hh e)
  have comp := eventually_all.mpr fun e =>
    trans (d₀ e) (u₀ e) (r₀ e) (hd e).1 (hd e).2.2 (hr e) (hd e).2.1 ((hh e).mono fun _ u => u.2)
  have proj : Tendsto (@Prod.fst E ℂ) (𝓝 o) (𝓝 o.1) := continuousAt_fst
  refine ⟨r₀,he,?_⟩
  filter_upwards [proj.eventually good,comp] with m hm hp
  intro e
  exact ⟨(hm e).1,(hm e).2.1,(hm e).2.2,evalAtV6 j4 (hp e).1,(hp e).2.1,(hp e).2.2,
    fun f g => opticalRatios (S := fun e => r₀ e m.1) (fun i => (hm i).2.1) e f g (σ m)⟩

private theorem optODE {τ σ : E × ℂ → ℂ} {p : E} {t : ℂ} {k : ℂ}
    (frame : IsJointOpticalFrameV6 τ σ (p,t))
    (he : scalarSchwarzian (fun u => τ (p,u)) t = 2 * k) :
    σ (p,t) ≠ 0 ∧
    iteratedDeriv 2 (fun u => σ (p,u)) t + k * σ (p,t) = 0 ∧
    iteratedDeriv 2 (fun u => σ (p,u) * τ (p,u)) t + k * (σ (p,t) * τ (p,t)) = 0 := by
  obtain ⟨_,_,_,_,hn,_,_,_,a,b,_⟩ := frame
  have hk : scalarSchwarzian (fun u => τ (p,u)) t / 2 = k := by
    rw [he,mul_div_cancel_left₀ _ two_ne_zero]
  rw [← hk]
  exact ⟨hn,a,b⟩

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 9000 in
/-- Start with each pointed patch of the finite comparison theorem. Shrink
it for the joint affine representative and intersect the finitely many
incidence germs before varying the optical frame. Trivialize the derivative
square map on the product. The initialized root, its companion and their
Taylor reductions can then be transported by the original comparisons.
Retain the fixed decomposition and use the same readings in the local
inverse and the parallel moving pencil. -/
theorem S_8_1_marked_short_ray_comparison_v6_v1 (family : T_8_1_shared_ray_pencils_v5)
    (bridge : T_8_1_incident_clock_transport_v6)
    (cols : T_8_1_joint_optical_columns_v6)
    (root : T_d_1_marked_density_frame_comparison)
    (marked : T_8_1_marked_clock_fibres_v6)
    (j4 : T_j_4_optical_point_pencil_and_affine_slice_v1) :
    T_8_1_marked_short_ray_comparison_v6 := by
  classical
  unfold T_8_1_marked_short_ray_comparison_v6
  intro evaluated rt lift ι A ii ia κ ik k Ω L S T hS hT aS aT H patch P₀ Z₀ hP hPO hZ core
  obtain ⟨realize,clock,transport⟩ := bridge
  have localPatch (a b : Bool) (o : GenerationParam k × R4Z) (ho : o ∈ core) :
      ∃ r > 0, patch a b o r := by
    let p := o.1
    let z := o.2
    have hp : p ∈ Ω := hPO ho.1
    obtain ⟨δ,hδ,points⟩ := family S T hS hT aS aT H {p} {z}
      isCompact_singleton (Set.singleton_subset_iff.mpr hp) isCompact_singleton
    obtain ⟨s,R₀,cover,good⟩ := points a b
    obtain ⟨v,hv,_⟩ := cover o ⟨rfl,rfl⟩
    obtain ⟨hδ',hv'⟩ := good v hv
    have e : v.val = o := Prod.ext v.property.1 v.property.2
    rw [e] at hv'
    obtain ⟨ρ,i,c,b',j,f,F,K,K',d,u,hρ,hi,legs,coh,images,fibres⟩ := hv'
    obtain ⟨τ,hτ,law⟩ := clock S hS p hp (aS p hp) a b z i hi
    have inc := ((hS.2.2.2 p hp).2 a b z i hi).2.1
    have near := pencil_rad (hτ.eventually_analyticAt.and inc.eventually_analyticAt)
    obtain ⟨r,hr,hr',hreg,hclock⟩ :=
      ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
        (((gt_mem_nhds (hδ.trans hδ')).and (near.and (pencil_rad law))).filter_mono
          nhdsWithin_le_nhds)).exists
    have sub := ball_subset_ball (x := ((p,(0 : MPt)),z)) hr'.le
    refine ⟨r,hr,ρ,i,c,b',j,f,F,K,K',d,u,τ,hr'.trans hρ,hi,
      fun t ht => (hreg t ht).1,?_,coh,fun t ht => images t (sub ht),?_⟩
    · intro e
      obtain ⟨op,mem,ha,front,back⟩ := legs e
      refine ⟨op,mem,ha.mono (ball_subset_ball hr'.le),?_,back⟩
      intro x hx
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := front x hx
      exact ⟨h₁,h₂,h₃,hr'.trans h₄,h₅⟩
    intro q hq
    obtain ⟨hqΩ,hqy,V,R,W,U,h,P,hV,hleg,re⟩ := fibres q (ball_subset_ball hr'.le hq)
    refine ⟨hqΩ,hqy,V,R,W,U,h,P,hV,hleg,re,?_⟩
    have hs := hS.2.2.1 q hqΩ
    have ht (e : A) := (hT e).2.2.1 q hqΩ
    obtain ⟨C,g,hC⟩ := realize (S q) hs
    choose D g' hD using fun e => realize (T e q) (ht e)
    have tr (e : A) := transport (S q) (T e q) C g (D e) (g' e) hs (ht e)
      hC (hD e) (h e) (hleg e).1
    choose i' j' P' B Q hp' hb hQ hPe using fun e => (hleg e).2.2.2.2
    let y := r4Coord (S q) 0 a b z i
    let slot := fun v : MPt × R4Z => ((q,v.1),v.2)
    let coord := fun v : MPt × R4Z => r4Chart S a b i (slot v)
    have center : slot (0,z) ∈ ball ((p,0),z) r := by
      simp only [slot,Metric.mem_ball,Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨⟨hq,hr⟩,hr⟩
    have hsee : r4Sees (S q) 0 a b z i := (images _ (sub center)).1
    have hits e : y ∈ ((P' e |>.comp (B e)).comp (Q e).inverse).ray.source := by
      rw [← hPe e]
      exact (re.self_of_nhds.2 e).1
    choose N hN read using fun e =>
      (tr e).2.2 V (W e) R (U e) hV (hleg e).2.2.1 i (j e) (i' e) (j' e)
        (P' e) (B e) (Q e) (hp' e) (hb e) (hQ e) a b z hsee (hits e)
    obtain ⟨N₀,hn₀,_,test⟩ := hclock q hq C g hC
    have hslot : ContinuousAt slot (0,z) :=
      (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
    have hco : ContinuousAt coord (0,z) := (hreg _ center).2.continuousAt.comp hslot
    have hfst : Tendsto (@Prod.fst MPt R4Z) (𝓝 (0,z)) (𝓝 0) := continuousAt_fst
    have op := hslot.eventually (isOpen_ball.eventually_mem center)
    have read' := hco.eventually (re.and (eventually_all.mpr read))
    have ns := eventually_all.mpr fun e => hfst.eventually (hN e)
    obtain ⟨N',sub',open',mem'⟩ := _root_.mem_nhds_iff.mp
      (op.and (read'.and (ns.and (show ∀ᶠ v in 𝓝 ((0 : MPt),z), v ∈ N₀ from hn₀))))
    refine ⟨C,g,D,g',N',hC.1,hC.2.1,
      fun e => ⟨(hD e).1,(hD e).2.1,(tr e).1,(tr e).2.1⟩,open',mem',?_,?_,?_⟩
    · intro e
      refine ⟨i' e,j' e,P' e,B e,Q e,hp' e,hb e,hQ e,hPe e,?_⟩
      intro v hv w' W' J X Y M t t'
      obtain ⟨_,⟨eqs,rd⟩,nhit,hv₀⟩ := sub' hv
      obtain ⟨_,hsv,_,hvτ,_⟩ := test v hv₀
      have r := rd e
      have ee := eqs.2 e
      have ek : (P e).ray w' = K e (q,w') := ee.2.1
      have ed : (P e).unit w' = d e (q,w') := ee.2.2.1
      have eu : (P e).shift w' = u e (q,w') := ee.2.2.2.1
      have hj := r.2.2.1
      have compare := r.2.2.2.1
      have act := (r.2.2.2.2 v.1 (nhit e) a b v.2 hsv rfl).2.1
      dsimp only at hj compare act
      change (P e).ray (coord v) = K e (q,coord v) at ek
      change (P e).unit (coord v) = d e (q,coord v) at ed
      change (P e).shift (coord v) = u e (q,coord v) at eu
      rw [← hPe e,ek] at hj
      rw [← hPe e,ek,ed,eu] at compare
      rw [← hPe e,ek,ed,eu,hvτ] at act
      have law : M (t,C.e0) = (t',(D e).e0) := by
        rw [hC.2.1.2.2.1,(hD e).2.1.2.2.1]
        exact Prod.ext (by simp [M,t']) rfl
      have cg : J.mulVec (X (t,C.e0)) = Y (M (t,C.e0)) ∧
          J⁻¹.mulVec (Y (M (t,C.e0))) = X (t,C.e0) :=
        ⟨(compare (t,C.e0)).1,(compare (t,C.e0)).2.1⟩
      rw [law] at cg
      exact ⟨hj,compare,act,law,cg⟩
    · intro Q₀ τ₀ o₀ A₀ w t₀
      have ass : AnalyticAt ℂ (fun t : GenerationParam k × (MPt × R4Z) => ((t.1,t.2.1),t.2.2)) o₀ :=
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_snd.comp analyticAt_snd)
      have hQ₀ : AnalyticAt ℂ Q₀ o₀ := (hreg _ center).2.comp_of_eq ass rfl
      have hτ₀ : AnalyticAt ℂ τ₀ o₀ := (hreg _ center).1.comp_of_eq ass rfl
      obtain ⟨B₀,σ,ρ₀,F₀,hpos,hF₀,left,right,short⟩ :=
        marked C g q a b z i N' Q₀ τ₀ hC.1 hC.2.1.2.1 hC.2.1.2.2.1 hQ₀ hτ₀
          (open'.mem_nhds mem') (by
            intro v hv
            obtain ⟨hc,_,hcoord,hτ',_⟩ := test v (sub' hv).2.2.2
            exact ⟨hc,hcoord,hτ'⟩)
      refine ⟨B₀,σ,ρ₀,F₀,hpos,hF₀,left,?_,?_,short⟩
      · filter_upwards [right] with m hm
        exact ⟨hm.1,hm.2.1,hm.2.2.1,evalAtV6 j4 hm.2.2.2⟩
      intro T₁
      refine ⟨⟨fun e => d e (q,w) ^ ((2 : ℂ)⁻¹),?_⟩,?_⟩
      · intro e
        simpa only [Nat.cast_ofNat] using (Complex.cpow_nat_inv_pow (d e (q,w)) (n := 2) (by decide))
      intro β hβ
      have hd (e : A) : AnalyticAt ℂ (d e) (q,w) ∧ d e (q,w) ≠ 0 ∧ AnalyticAt ℂ (u e) (q,w) := by
        obtain ⟨_,hd,hu,hn,_⟩ := (legs e).2.2.2.1 (q,w) hqy
        exact ⟨hd,norm_pos_iff.mp ((hδ.trans hδ').trans hn),hu⟩
      have unit : (1 : ℂ)^2 * opticalDtV6 Prod.snd (A₀ o₀) = 1 := by
        change (1 : ℂ)^2 * deriv id t₀ = 1
        simp
      obtain ⟨l,hl,fr,chg,_⟩ := cols Prod.snd (A₀ o₀) 1 analyticAt_snd unit
      have same : l =ᶠ[𝓝 (A₀ o₀)] σ := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,uniq,_⟩ := right.self_of_nhds.2.2.2
        have h₀ : l (A₀ o₀) = σ (A₀ o₀) :=
          hl.trans (right.self_of_nhds.2.2.1.trans hC.2.1.2.2.1).symm
        exact uniq _ id l continuousAt_id rfl fr.self_of_nhds.2.1.continuousAt h₀
          fr.self_of_nhds.2.2.2.2.2.2.1
      obtain ⟨r₀,he,ht⟩ := optChange j4 root (d₀ := d) (u₀ := u) hd chg β hβ
      exact ⟨r₀,l,he,same,ht⟩
    intro v hv w
    obtain ⟨hin,⟨eqs,rd⟩,_,hv₀⟩ := sub' hv
    obtain ⟨hc,hsv,hcoord,hvτ,tests⟩ := test v hv₀
    refine ⟨hsv,hc,hcoord,hvτ,?_⟩
    intro γ ζ t E E' O G o' γq ζq hγ hζ ev tO hG T₀ Y d₀ u₀ T₁
    have ev₀ : ((q,γ o'),ζ o') = slot v := by
      exact congrArg slot ev
    have a₀ : AnalyticAt ℂ T₀ o' :=
      (hreg _ hin).1.comp_of_eq ((analyticAt_fst.prod hγ).prod hζ) ev₀
    have y₀ : Y q = (q,w) := Prod.ext rfl (congrArg (r4Chart S a b i) ev₀)
    have aY : AnalyticAt ℂ Y q := by
      have at' : AnalyticAt ℂ (fun q => (q,t)) q := analyticAt_id.prod analyticAt_const
      exact analyticAt_id.prod ((hreg _ hin).2.comp_of_eq
        ((analyticAt_id.prod (hγ.comp_of_eq at' rfl)).prod (hζ.comp_of_eq at' rfl)) ev₀)
    have hD₀ (e : A) : AnalyticAt ℂ (d₀ e) q ∧ d₀ e q ≠ 0 ∧ AnalyticAt ℂ (u₀ e) q := by
      obtain ⟨_,hd,hu,hn,_⟩ := (legs e).2.2.2.1 (q,w) eqs.1
      refine ⟨hd.comp_of_eq aY y₀,?_,hu.comp_of_eq aY y₀⟩
      change d e (Y q) ≠ 0
      rw [y₀]
      exact norm_pos_iff.mp ((hδ.trans hδ').trans hn)
    have nz : opticalDtV6 T₀ o' ≠ 0 :=
      (tests γq ζq E E' O G w t hG tO (congrArg Prod.fst ev) (congrArg Prod.snd ev)).1
    refine ⟨a₀,nz,optRoot nz,?_,?_,?_⟩
    · intro h₀
      rw [hC.2.1.2.2.1,h₀,one_pow,mul_one]
    · refine ⟨fun e => d₀ e q ^ ((2 : ℂ)⁻¹),?_⟩
      intro e
      simpa only [Nat.cast_ofNat] using (Complex.cpow_nat_inv_pow (d₀ e q) (n := 2) (by decide))
    intro b₀ hb₀
    obtain ⟨σ,hσ,fr,chg,real⟩ := cols T₀ o' b₀ a₀ hb₀
    refine ⟨σ,hσ,fr.mono (fun _ u => evalAtV6 j4 u),real,?_,optChange j4 root (d₀ := d₀) (u₀ := u₀) hD₀ chg⟩
    have atTime : Tendsto (fun u => (q,u)) (𝓝 t) (𝓝 o') := continuousAt_const.prodMk continuousAt_id
    intro l hl hl₀ hlsq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,uniq,_⟩ := fr.self_of_nhds
    have same : l =ᶠ[𝓝 t] fun u => σ (q,u) :=
      uniq t (fun u => (q,u)) l (continuousAt_const.prodMk continuousAt_id) rfl hl
        (hl₀.trans hσ.symm) hlsq
    refine ⟨same,?_⟩
    have ray : Tendsto (fun u => (γq u,ζq u)) (𝓝 t) (𝓝 v) := by
      have ht' := (hγ.continuousAt.prodMk hζ.continuousAt).tendsto
      rw [ev] at ht'
      exact ht'.comp atTime
    filter_upwards [atTime.eventually fr,ray.eventually (open'.eventually_mem hv),
      hG.2.2.1.eventually_mem tO,same.eventually_nhds] with t' ht' hv' htO hs₀
    obtain ⟨_,_,nhit,hn₀'⟩ := sub' hv'
    obtain ⟨_,hs',hc',hvτ',tests'⟩ := test _ hn₀'
    have eq := (tests' γq ζq E E' O G w t' hG htO rfl rfl).2
    have hw : r4Coord (S q) (γq t') a b (ζq t') i = w :=
      hc'.trans (hG.2.2.2.2.2.2 t' htO).2.1
    obtain ⟨nσ,os,oc⟩ := optODE ht' eq
    have es : l =ᶠ[𝓝 t'] fun u => σ (q,u) := hs₀
    have ec : (fun u => l u * T₀ (q,u)) =ᶠ[𝓝 t'] fun u => σ (q,u) * T₀ (q,u) :=
      es.mul (EventuallyEq.refl _ (fun u => T₀ (q,u)))
    have nl : l t' ≠ 0 := es.eq_of_nhds.symm ▸ nσ
    intro s' c'
    refine ⟨hvτ',?_,?_,?_⟩
    · change iteratedDeriv 2 l t' + opticalPotential G t' * l t' = 0
      rw [es.iteratedDeriv_eq 2,es.eq_of_nhds]
      exact os
    · change iteratedDeriv 2 (fun u => l u * T₀ (q,u)) t' +
        opticalPotential G t' * (l t' * T₀ (q,t')) = 0
      rw [ec.iteratedDeriv_eq 2,es.eq_of_nhds]
      exact oc
    intro e τ' W' X Z Xs Ys
    have r := rd e
    have ee := eqs.2 e
    have ek : (P e).ray w = K e (q,w) := ee.2.1
    have ed : (P e).unit w = d e (q,w) := ee.2.2.1
    have eu : (P e).shift w = u e (q,w) := ee.2.2.2.1
    have r' := r.2.2.2.2 (γq t') (nhit e) a b (ζq t') hs' hw
    have act := r'.2.1
    have val := r'.2.2 (s' t') nl
    have htval : C.tau (γq t') a b (ζq t') i = T₀ (q,t') := hvτ'
    have he' : τ' = (d e (q,w))⁻¹ * T₀ (q,t') + u e (q,w) := by
      change (d e (Y q))⁻¹ * T₀ (q,t') + u e (Y q) = _
      rw [y₀]
    refine ⟨?_,i' e,j' e,P' e,B e,Q e,hp' e,hb e,hQ e,hPe e,?_⟩
    · rw [← hPe e,ek,ed,eu,htval,← he'] at act
      exact act
    · dsimp only at val
      rw [← hPe e,ek,ed,eu,htval,← he'] at val
      exact val
  have goal := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    pencil_select (show IsCompact core from hP.prod hZ) (patch a b) (localPatch a b)
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (goal.filter_mono nhdsWithin_le_nhds)).exists

end ProjectiveTwistorEinsteinGerms.Cards
end
