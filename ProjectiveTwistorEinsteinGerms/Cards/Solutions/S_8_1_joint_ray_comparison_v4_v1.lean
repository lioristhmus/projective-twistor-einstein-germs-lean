module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_ray_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_holomorphic_image_angle_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_incidence_section_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix




set_option maxHeartbeats 1700000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type} {k : ℕ}

private theorem atlasSame_symm_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private abbrev Kod (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) (v : MPt) :=
  skyKod (r4Phi s) (r4Alpha s) (r4Q s) x v a b z i

private theorem inc {s : RayTuple ι} {l : ℂ} (h : IsRayObjectT l s) :
    IsSkyIncidence (r4U s) (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s) := by
  rcases s with ⟨U,O,φ,α,c,Q,G,F,I,Y,T⟩
  exact h.1.1

private theorem chartScale (seg : T_4_3_sky_segre_frame) (s : RayTuple ι)
    {x : MPt} (hs : IsSkyAt (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s) x)
    (a b z i i') (hi : r4Sees s x a b z i) (hi' : r4Sees s x a b z i') :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ v, Kod s x a b z i' v = u * Kod s x a b z i v := by
  obtain ⟨L,t,_,nn,eq⟩ := seg _ _ _ _ _ _ x hs
  have n := nn a b z i hi
  refine ⟨t a b z i' / t a b z i, div_ne_zero (nn _ _ _ _ hi') n,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := L.surjective v
  unfold Kod
  rw [eq w _ _ _ _ hi',eq w _ _ _ _ hi,← mul_assoc,div_mul_cancel₀ _ n]

private def Image (s : RayTuple ι) (t : RayTuple κ) (h : RayHom ι κ) (x : MPt)
    (f : MPt → MPt) (a b : Bool) (z : R4Z) (i : ι) : Prop :=
  ∃ (c d : Bool) (w : R4Z) (j : κ) (μ : ℂ),
    AtlasMapsTo (r4O s) (r4Phi s) (r4O t) (r4Phi t)
      h.2.1 h.2.2.2.1 (i,r4Coord s x a b z i) (r4Q t (f x) c d w) ∧
    r4Sees t (f x) c d w j ∧ μ ≠ 0 ∧
    ∀ v, Kod t (f x) c d w j (fderiv ℂ f x v) = μ * Kod s x a b z i v

private theorem image (seg : T_4_3_sky_segre_frame) (rk : T_4_3_ray_comparison_kodaira)
    (s : RayTuple ι) (t : RayTuple κ) {l : ℂ} (hs : IsRayObjectT l s)
    (ht : IsRayObjectT l t) (h : RayHom ι κ) (hh : IsRayComparisonT s t h)
    (f : MPt → MPt) (he : h.1 =ᶠ[𝓝 (0 : MPt)] f) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, r4Sees s x a b z i → Image s t h x f a b z i := by
  have chi := inc hs
  have kh := rk l _ _ s t h hs ht hh
  rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases t with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  rcases h with ⟨ψ,V,W,g,r,B⟩
  have maps := hh.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [kh,maps,chi.2.2.2,he.eventually_nhds] with x hx hm sk ex
  intro a b z i hi
  obtain ⟨r₁,r₂,hrr⟩ := hm
  obtain ⟨⟨i',y⟩,hy,hv,_⟩ := hrr a b z
  have hd : AtlasInChart O (Q x a b z) i' := hy.1
  have e : atlasCoord φ (Q x a b z) i' = y := hy.2
  have hi' : atlasCoord φ (Q x a b z) i' ∈ V i' := by rw [e]; exact hv
  obtain ⟨d,d',w,j,m,ha,hj,hn,hk⟩ := hx a b z i' hd hi'
  let S : RayTuple ι := (U,O,φ,α,c,Q,G,H,I,Y,T)
  obtain ⟨u,nu,hu⟩ := chartScale seg S sk a b z i i' hi hd
  change ψ =ᶠ[𝓝 x] f at ex
  have ep : ψ x = f x := ex.self_of_nhds
  have ed : fderiv ℂ ψ x = fderiv ℂ f x := ex.fderiv_eq
  rw [ep] at ha hj hk
  rw [ed] at hk
  refine ⟨d,d',w,j,m*u,?_,hj,mul_ne_zero hn nu,?_⟩
  · refine ⟨(i',atlasCoord φ (Q x a b z) i'),?_,hi',ha⟩
    have a₁ : AtlasSame O φ (Q x a b z) (i,atlasCoord φ (Q x a b z) i) := ⟨hi,rfl⟩
    have a₂ : AtlasSame O φ (Q x a b z) (i',atlasCoord φ (Q x a b z) i') := ⟨hd,rfl⟩
    exact atlasSame_trans_o3 chi.1 (atlasSame_symm_o3 chi.1 a₁) a₂
  · intro v
    exact (hk v).trans (by rw [mul_assoc]; exact congrArg (m * ·) (hu v))

private theorem slice' {A W : Type} [TopologicalSpace A] [TopologicalSpace W] {p : A} {w : W}
    {f : A × W → Prop} (h : ∀ᶠ t in 𝓝 (p,w), f t) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 w, f (q,x) := by
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hu] with q hq
  filter_upwards [hv] with x hx
  exact sub (show (q,x) ∈ U ×ˢ V from ⟨hq,hx⟩)

theorem S_8_1_joint_ray_comparison_v4_v1
    (ang : T_8_1_holomorphic_image_angle_v4) (subm : T_8_1_incidence_section_v4)
    (rk : T_4_3_ray_comparison_kodaira) (seg : T_4_3_sky_segre_frame) :
    T_8_1_joint_ray_comparison_v4 := by
  intro ι κ k Ω L S T hS hT p hp as' at' f hf hj ex a b z i hi
  obtain ⟨h,hh,hg⟩ := ex
  let y (q) := r4Coord (S q) 0 a b z i
  have hi0 := (hS.2.2.2 p hp).2 a b z i hi
  obtain ⟨c,d,w,j,μ,_,ht,hm,hk⟩ := (image seg rk _ _ (hS.2.2.1 p hp)
    (hT.2.2.1 p hp) h hh _ hg).self_of_nhds _ _ _ _ hi
  have f0 := hj.self_of_nhds.1
  dsimp only at ht hk
  rw [f0] at ht hk
  have base : ∀ v, Kod (T p) 0 c d w j v = μ * Kod (S p) 0 a b z i v := by
    intro v
    have H := hk v
    rw [hj.self_of_nhds.2.fderiv] at H
    exact H
  obtain ⟨F,ha,F0,han,sel⟩ := ang S T hS hT p hp as' at' f hf hj a b z i hi
    c d w j ht ⟨μ,hm,base⟩
  obtain ⟨s,hs,h0,hq,sec'⟩ := subm S hS p hp a b z i hi
  let g (t : GenerationParam k × R4Y) := ((t.1,(s t).1),(s t).2)
  let A (t : R4Base k × R4Z) := r4Coord (T t.1.1) (f t.1) c d (F t) j
  have ag : AnalyticAt ℂ g (p,y p) := (analyticAt_fst.prod (analyticAt_fst.comp hs)).prod
    (analyticAt_snd.comp hs)
  have g0 : g (p,y p) = ((p,(0 : MPt)),z) := by
    have eq : s (p,y p) = (0,z) := h0
    simp only [g,eq]
  let K := A ∘ g
  have k0 : K (p,y p) = r4Coord (T p) 0 c d w j := by
    rw [show K (p,y p) = A (g (p,y p)) from rfl,g0]
    simp only [A,F0,f0]
  refine ⟨c,d,w,j,F,K,ht,ha,F0,han.comp_of_eq ag g0,k0,?_⟩
  have ct : ContinuousAt y p := hi0.2.1.continuousAt.comp_of_eq
    (show ContinuousAt (fun q => ((q,(0 : MPt)),z)) p from
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const) rfl
  have ct' : Tendsto (fun q => (q,y q)) (𝓝 p) (𝓝 (p,y p)) := continuousAt_id.prodMk ct
  have op : ∀ᶠ q in 𝓝 p, ∀ᶠ u : MPt × R4Z in 𝓝 (0,z), r4Sees (S q) u.1 a b u.2 i := by
    have hproj : Tendsto (fun t : GenerationParam k × (MPt × R4Z) => ((t.1,t.2.1),t.2.2))
        (𝓝 (p,(0,z))) (𝓝 ((p,(0 : MPt)),z)) :=
      (continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd
    exact slice' (hproj.eventually hi0.1)
  filter_upwards [hS.1.mem_nhds hp,hj,hq,op,sel,ct'.eventually hs.eventually_analyticAt,
    ct'.eventually sec'.eventually_nhds] with q hqo hfq hsq hsees hsel hs' hsec
  intro h' hh' he'
  have im := image seg rk _ _ (hS.2.2.1 q hqo) (hT.2.2.1 q hqo) h' hh' _ he'
  have tend : Tendsto (fun u : MPt × R4Z => f (q,u.1)) (𝓝 (0,z)) (𝓝 0) := by
    have e : ContinuousAt (fun x => f (q,x)) 0 := hfq.2.continuousAt
    have ht' := (e.comp (x := ((0 : MPt),z)) (f := Prod.fst) continuousAt_fst).tendsto
    simp only [Function.comp_apply,hfq.1] at ht'
    exact ht'
  have chart := inc (hT.2.2.1 q hqo)
  have first : ∀ᶠ u : MPt × R4Z in 𝓝 (0,z),
      r4Sees (S q) u.1 a b u.2 i ∧ r4Sees (T q) (f (q,u.1)) c d (F ((q,u.1),u.2)) j ∧
      AtlasMapsTo (r4O (S q)) (r4Phi (S q)) (r4O (T q)) (r4Phi (T q)) h'.2.1 h'.2.2.2.1
        (i,r4Coord (S q) u.1 a b u.2 i) (j,A ((q,u.1),u.2)) := by
    have fst : Tendsto Prod.fst (𝓝 ((0 : MPt),z)) (𝓝 0) := continuousAt_fst
    filter_upwards [hsees,hsel,fst.eventually im,tend.eventually chart.2.2.2] with u hu htu hx hc
    obtain ⟨c',d',w',j',m,⟨r,hr,hr',hm⟩,hj',n,e⟩ := hx a b u.2 i hu
    have se := htu.2 c' d' w' j' hj' m n e
    have same := hc.1 _ _ _ _ _ _ se
    refine ⟨hu,htu.1,r,hr,hr',?_⟩
    exact atlasSame_trans_o3 chart.1
      (atlasSame_trans_o3 chart.1 hm (atlasSame_symm_o3 chart.1 same)) ⟨htu.1,rfl⟩
  refine ⟨first,?_⟩
  have ht' : Tendsto (fun y' => (q,y')) (𝓝 (y q)) (𝓝 (q,y q)) :=
    continuousAt_const.prodMk continuousAt_id
  have ht'' : Tendsto (fun y' => s (q,y')) (𝓝 (y q)) (𝓝 (0,z)) := by
    have hh0 : s (q,y q) = (0,z) := hsq
    rw [← hh0]
    exact hs'.continuousAt.tendsto.comp ht'
  filter_upwards [ht''.eventually first,ht'.eventually hsec] with v hv he
  have hvo := hv.2.2
  rw [he.2] at hvo
  exact hvo

end ProjectiveTwistorEinsteinGerms.Cards
