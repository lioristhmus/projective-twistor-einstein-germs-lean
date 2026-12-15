module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_affine_section_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_analytic_linear_observation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1700000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type}

private abbrev rAtlas (S : RayTuple ι) :=
  IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S)
private abbrev rCompat (S : RayTuple ι) (x : MPt) :=
  IsSkyChartCompatible (r4O S) (r4Phi S) (r4Q S x)
private abbrev rBun (S : RayTuple ι) :=
  IsHoloBundle (r4U S) (r4O S) (r4Phi S) 6 (r4G S)

private theorem rOverlap {S : RayTuple ι} (h : rAtlas S)
    {q : ι × R4Y} {i j} (hi : AtlasInChart (r4O S) q i) (hj : AtlasInChart (r4O S) q j) :
    atlasCoord (r4Phi S) q i ∈ r4O S i j ∧
    r4Phi S i j (atlasCoord (r4Phi S) q i) = atlasCoord (r4Phi S) q j := by
  obtain ⟨_,_,_,_,map,inv,tri,_⟩ := h
  have m := map _ _ hi
  have e := inv _ _ _ hi
  have l := tri i q.1 j _ m (by rw [e]; exact hj)
  rw [e] at l
  exact ⟨l.1,l.2.symm⟩

private theorem rRepr {S : RayTuple ι} (h : rAtlas S) {x} (hc : rCompat S x)
    {a b z c d w} (h' : P1P1Same a b z c d w) (i : ι) (h₁ : r4Sees S x a b z i) :
    r4Sees S x c d w i ∧ r4Coord S x a b z i = r4Coord S x c d w i := by
  obtain ⟨h₀,he⟩ := hc _ _ _ _ _ _ h'
  obtain ⟨hi,hi'⟩ := rOverlap h h₀ h₁
  unfold r4Sees AtlasInChart r4Coord atlasCoord
  unfold atlasCoord at hi hi'
  rw [he] at hi hi'
  exact ⟨hi,hi'.symm⟩
private theorem rCoc {S : RayTuple ι} (h : rAtlas S) (g : rBun S)
    (q : ι × R4Y) (i : ι) (hi : AtlasInChart (r4O S) q i) :
    r4G S i i (atlasCoord (r4Phi S) q i) = 1 ∧
    ∀ j l, AtlasInChart (r4O S) q j → AtlasInChart (r4O S) q l →
      r4G S j l (atlasCoord (r4Phi S) q j) * r4G S i j (atlasCoord (r4Phi S) q i) =
        r4G S i l (atlasCoord (r4Phi S) q i) := by
  refine ⟨g.2.1 i _ ((h.2.1 i i).2 (rOverlap h hi hi).1),?_⟩
  intro j l hj hl
  obtain ⟨hm,he⟩ := rOverlap h hi hj
  have hh := g.2.2 i j l _ hm (by rw [he]; exact (rOverlap h hj hl).1)
  rw [he] at hh
  exact hh
private abbrev Raw (Λ : ℂ) (S : RayTuple ι) :=
  IsRayData Λ (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
    (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S)

private abbrev Visible (S : RayTuple ι) (x : MPt) :=
  ∀ a b z i, r4Sees S x a b z i →
    (∀ᶠ w : MPt × R4Z in 𝓝 (x,z), r4Sees S w.1 a b w.2 i) ∧
    DifferentiableAt ℂ (fun w : MPt × R4Z => r4Coord S w.1 a b w.2 i) (x,z)

private theorem rOwn {S : RayTuple ι} {x} (hc : rCompat S x) (a b : Bool) (z : R4Z) :
    r4Sees S x a b z (r4Q S x a b z).1 :=
  (hc a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1

private theorem rVisible {S : RayTuple ι} {x} (hc : Visible S x)
    {a b z i} (h : r4Sees S x a b z i) :
    (∀ᶠ w in 𝓝 z, r4Sees S x a b w i) ∧
      DifferentiableAt ℂ (fun w => r4Coord S x a b w i) z := by
  have d : DifferentiableAt ℂ (fun w => (x,w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact ⟨d.continuousAt.eventually (hc _ _ _ _ h).1,(hc _ _ _ _ h).2.comp z d⟩
private theorem rIn {S : RayTuple ι} (ha : rAtlas S) {x a b z i} (hi : r4Sees S x a b z i) :
    r4Coord S x a b z i ∈ r4U S i :=
  (ha.2.1 i i).2 (rOverlap ha hi hi).1
private abbrev Sec (ι : Type) := Fin 6 → Bool → Bool → R4Z → ι → R4V

private abbrev Valid (S : RayTuple ι) (x : MPt) (E : Sec ι) :=
  (∀ m, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E m)) ∧
  ∀ a b z i, r4Sees S x a b z i → LinearIndependent ℂ (fun m => E m a b z i)

private abbrev Aff (S : RayTuple ι) (x : MPt) (E : Sec ι) (c : R4V) :=
  ∀ a b z i, r4Sees S x a b z i →
    ∃ t : ℂ, ∑ l, c l • E l a b z i =
      r4Y S i (r4Coord S x a b z i) + t • r4T S i (r4Coord S x a b z i)

private theorem rEither {S : RayTuple ι} (h : rAtlas S) {x} (hc : rCompat S x)
    {a b z c e p} (hp : P1P1Same a b z c e p) (i : ι) :
    r4Sees S x a b z i ↔ r4Sees S x c e p i := by
  refine ⟨fun hi => (rRepr h hc hp i hi).1,?_⟩
  intro hi
  obtain ⟨hh,he⟩ := hc _ _ _ _ _ _ hp
  unfold r4Sees AtlasInChart at hi ⊢
  exact (h.2.2.2.2.2.2.1 _ _ _ _ hh (by rwa [he])).1

private theorem splitSky (cousin : T_4_2_sky_arbitrary_cover_h1)
    {S : RayTuple ι} {Λ : ℂ} (hs : Raw Λ S) {x} (hc : rCompat S x) (v : Visible S x)
    (t : Bool → Bool → R4Z → ι → R4V)
    (ht : IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 1 1 t)
    (hn : SkyNowhereZero (r4O S) (r4Q S x) t)
    (hm : ∀ a b z i, r4Sees S x a b z i →
      ∃ u : ℂ, t a b z i = u • r4T S i (r4Coord S x a b z i)) :
    ∃ F : Bool → Bool → R4Z → ι → R4V,
      IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 F ∧
      ∀ a b z i, r4Sees S x a b z i →
        ∃ u : ℂ, F a b z i = r4Y S i (r4Coord S x a b z i) +
          u • r4T S i (r4Coord S x a b z i) := by
  have ha : rAtlas S := hs.1.1
  have hG : rBun S := hs.2.1
  have hY := hs.2.2.2.2.1
  let W := fun a b i => {z | r4Sees S x a b z i}
  let Y := fun a b i z => r4Y S i (r4Coord S x a b z i)
  let G := fun a b i j z => r4G S i j (r4Coord S x a b z i)
  let c := fun a b i j z => Classical.epsilon fun u : ℂ =>
    (G a b i j z).mulVec (Y a b i z) = Y a b j z + u • t a b z j
  have he (a b i j z) (hi : z ∈ W a b i) (hj : z ∈ W a b j) :
      (G a b i j z).mulVec (Y a b i z) = Y a b j z + c a b i j z • t a b z j := by
    refine Classical.epsilon_spec (p := fun u : ℂ =>
      (G a b i j z).mulVec (Y a b i z) = Y a b j z + u • t a b z j) ?_
    obtain ⟨hij,heq⟩ := rOverlap ha hi hj
    obtain ⟨u,_,_,_,hu⟩ := hY.2.2 i j _ hij
    obtain ⟨v₀,hv₀⟩ := hm a b z j hj
    have hn₀ : v₀ ≠ 0 := fun h0 => hn _ _ _ _ hj (by rw [hv₀,h0,zero_smul])
    rw [heq] at hu
    refine ⟨u / v₀,?_⟩
    rw [hv₀,smul_smul,div_mul_cancel₀ _ hn₀]
    exact hu
  have hop (a b i) : IsOpen (W a b i) :=
    isOpen_iff_mem_nhds.mpr fun _ h => (rVisible v h).1
  have dy (a b i z) (hi : z ∈ W a b i) : DifferentiableAt ℂ (Y a b i) z :=
    (((hY.1 i).1).differentiableAt ((ha.1 i).mem_nhds (rIn ha hi))).comp z (rVisible v hi).2
  have diff (a b i j) : DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j) := by
    intro z hz
    let f := fun u => (G a b i j u).mulVec (Y a b i u) - Y a b j u
    have hnear : ∀ᶠ u in 𝓝 z, f u = c a b i j u • t a b u j := by
      filter_upwards [((hop a b i).inter (hop a b j)).mem_nhds hz] with u h
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact he a b i j u h.1 h.2)
    have hh := (rOverlap ha hz.1 hz.2).1
    have dg (m n) : DifferentiableAt ℂ (fun u => G a b i j u m n) z := by
      have d := ((hG.1 i j m n).differentiableAt ((ha.2.1 i j).1.mem_nhds hh)).comp z (rVisible v hz.1).2
      exact d
    have df : DifferentiableAt ℂ f z := by
      refine DifferentiableAt.sub ?_ (dy a b j z hz.2)
      refine differentiableAt_pi.mpr fun m => ?_
      simp only [Matrix.mulVec,dotProduct]
      exact DifferentiableAt.fun_sum fun n _ =>
        (dg m n).fun_mul (differentiableAt_pi.mp (dy a b i z hz.1) n)
    obtain ⟨m,hne⟩ : ∃ m, t a b z j m ≠ 0 := by
      by_contra! h
      exact hn a b z j hz.2 (funext h)
    have dt : DifferentiableAt ℂ (fun u => t a b u j m) z :=
      differentiableAt_pi.mp ((ht.1 a b j).differentiableAt ((hop a b j).mem_nhds hz.2)) m
    refine DifferentiableAt.differentiableWithinAt
      (((differentiableAt_pi.mp df m).fun_mul (dt.fun_inv hne)).congr_of_eventuallyEq ?_)
    filter_upwards [hnear,dt.continuousAt.eventually_ne hne] with u hu hne'
    rw [hu,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_right₀ hne']
  have tri (a b i j k) (z) (hz : z ∈ W a b i ∩ W a b j ∩ W a b k) :
      c a b i j z + c a b j k z = c a b i k z := by
    obtain ⟨⟨hi,hj⟩,hk⟩ := hz
    have coc : G a b j k z * G a b i j z = G a b i k z :=
      (rCoc ha hG _ i hi).2 _ _ hj hk
    have htk : (G a b j k z).mulVec (t a b z j) = t a b z k :=
      (ht.2.1 a b z j k hj hk).symm
    apply smul_left_injective ℂ (hn a b z k hk)
    dsimp only
    apply add_left_cancel (a := Y a b k z)
    rw [← he a b i k z hi hk,← coc,← Matrix.mulVec_mulVec,he a b i j z hi hj,
      Matrix.mulVec_add,Matrix.mulVec_smul,htk,he a b j k z hj hk,add_smul,add_assoc,add_comm
        (c a b j k z • t a b z k)]
  have twist {a b z a' b' z'} (hp : P1P1Same a b z a' b' z') (i j : ι)
      (hi : z ∈ W a b i) (hj : z ∈ W a b j)
      (l : ℂ) (hl : l ≠ 0) (ht' : t a b z j = l • t a' b' z' j) :
      c a b i j z = l ^ (-1 : ℤ) * c a' b' i j z' := by
    obtain ⟨hui,ei⟩ := rRepr ha hc hp i hi
    obtain ⟨huj,ej⟩ := rRepr ha hc hp j hj
    have hh := he a b i j z hi hj
    simp only [Y,G,ei,ej,ht'] at hh
    have ee := he a' b' i j z' hui huj
    simp only [Y,G] at ee
    have hh' := add_left_cancel (hh.symm.trans ee)
    rw [smul_smul] at hh'
    have eq := smul_left_injective ℂ (hn a' b' z' j huj) hh'
    rw [← eq,zpow_neg_one,mul_comm (c a b i j z),inv_mul_cancel_left₀ hl]
  have left (t z : ℂ) (s : Bool) (h : t ≠ 0) : P1P1Same false s (t,z) true s (t⁻¹,z) :=
    ⟨Or.inr ⟨Bool.false_ne_true,h,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have right (t z : ℂ) (u : Bool) (h : z ≠ 0) : P1P1Same u false (t,z) u true (t,z⁻¹) :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,h,rfl⟩⟩
  obtain ⟨d,hd,hij,hb,ha'⟩ := cousin ι (-1) (-1) W c (Or.inl rfl) hop
    (fun a b u w => ⟨_,rOwn hc a b (u,w)⟩)
    (fun a i u w hw => rEither ha hc (right u w a hw) i)
    (fun b i u w hu => rEither ha hc (left u w b hu) i) diff tri
    (fun a i j u w hw hi hj => twist (right u w a hw) i j hi hj w hw (by
      simpa only [zpow_one] using ht.2.2.2 a (u,w) j hw hj ((rEither ha hc (right u w a hw) j).mp hj)))
    (fun b i j u w hu hi hj => twist (left u w b hu) i j hi hj u hu (by
      simpa only [zpow_one] using ht.2.2.1 b (u,w) j hu hj ((rEither ha hc (left u w b hu) j).mp hj)))
  let F := fun a b z i => Y a b i z + d a b i z • t a b z i
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_⟩
  · intro a b i z hi
    exact ((dy a b i z hi).add (((hd a b i).differentiableAt ((hop a b i).mem_nhds hi)).smul
      ((ht.1 a b i).differentiableAt ((hop a b i).mem_nhds hi)))).differentiableWithinAt
  · intro a b z i j hi hj
    have htg : (G a b i j z).mulVec (t a b z i) = t a b z j :=
      (ht.2.1 a b z i j hi hj).symm
    change F a b z j = (G a b i j z).mulVec (F a b z i)
    simp only [F,Matrix.mulVec_add,Matrix.mulVec_smul,he a b i j z hi hj,htg,hij a b i j z ⟨hi,hj⟩,
      add_assoc,← add_smul,sub_add_cancel]
  · intro b z i hz hi hu
    have eq := (rRepr ha hc (left z.1 z.2 b hz) i hi).2
    simp only [F,Y,ht.2.2.1 b z i hz hi hu,ha' b i z.1 z.2 hz hi,eq,zpow_zero,one_smul,
      zpow_one,zpow_neg_one,smul_smul]
    rw [mul_comm _ (d _ _ _ _),mul_assoc,inv_mul_cancel₀ hz,mul_one]
  · intro a z i hz hi hu
    have eq := (rRepr ha hc (right z.1 z.2 a hz) i hi).2
    simp only [F,Y,ht.2.2.2 a z i hz hi hu,hb a i z.1 z.2 hz hi,eq,zpow_zero,one_smul,
      zpow_one,zpow_neg_one,smul_smul]
    rw [mul_comm _ (d _ _ _ _),mul_assoc,inv_mul_cancel₀ hz,mul_one]
  · intro a b z i hi
    obtain ⟨u,hu⟩ := hm a b z i hi
    refine ⟨d a b i z * u,?_⟩
    unfold F Y
    rw [hu,smul_smul]
private def minor (T : R4V) (m n : Fin 6) (v : R4V) := v m * T n - v n * T m

private theorem minor_eval (v : Fin 6 → R4V) (c T : R4V) (m n : Fin 6) :
    ∑ l, minor T m n (v l) * c l = minor T m n (∑ l, c l • v l) := by
  simp only [minor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem minor_dep (v T : R4V) (nz : T ≠ 0) (h : ∀ m n, minor T m n v = 0) :
    ∃ t : ℂ, v = t • T := by
  obtain ⟨n,hn⟩ : ∃ n, T n ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨v n / T n,funext (fun m => ?_)⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hn]
  exact sub_eq_zero.mp (h m n)

private theorem regular {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (os : T_holo_osgood) {v : B → R4V} {y : B}
    (h : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ v t) : AnalyticAt ℂ v y := by
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp h
  exact AnalyticAt.pi fun i => os B U (fun b => v b i) op
    (fun w hw => (differentiableAt_pi.mp (sub hw) i).differentiableWithinAt) y mem

private theorem minor_hol {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {v t : B → R4V} {y : B} (a : AnalyticAt ℂ v y) (b : AnalyticAt ℂ t y) (m n) :
    AnalyticAt ℂ (fun z => minor (t z) m n (v z)) y := by
  have h (v : B → R4V) (hv : AnalyticAt ℂ v y) (i : Fin 6) :
      AnalyticAt ℂ (fun z => v z i) y :=
    ((ContinuousLinearMap.proj i : R4V →L[ℂ] ℂ).analyticAt (v y)).comp hv
  exact ((h _ a m).mul (h _ b n)).sub ((h _ a n).mul (h _ b m))

private structure Row (S : RayTuple ι) where
  a : Bool
  b : Bool
  z : R4Z
  i : ι
  hi : r4Sees S 0 a b z i
  m : Fin 6
  n : Fin 6


private theorem actual_coeff (hcous : T_4_2_sky_arbitrary_cover_h1) (co : T_4_3_sky_frame_const)
    {S : RayTuple ι} {Λ : ℂ} (hs : Raw Λ S) {x} (hc : rCompat S x) (v : Visible S x)
    (E : Sec ι) (hv : Valid S x E)
    (ht : ∃ t : Bool → Bool → R4Z → ι → R4V,
       IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 1 1 t ∧
       SkyNowhereZero (r4O S) (r4Q S x) t ∧
       ∀ a b z i, r4Sees S x a b z i →
         ∃ u : ℂ, t a b z i = u • r4T S i (r4Coord S x a b z i)) :
    ∃ c, Aff S x E c := by
  obtain ⟨t,ht,hn,hm⟩ := ht
  obtain ⟨F,hF,rel⟩ := splitSky hcous hs hc v t ht hn hm
  obtain ⟨M,hM⟩ := co ι (r4U S) (r4O S) (r4Phi S) (r4G S) (r4Q S x) E (fun _ => F)
    hs.1.1 hc (fun a b z => ⟨_,(rVisible v (rOwn hc a b z)).1⟩) hv.1 (fun _ => hF) hv.2
  refine ⟨fun l => M l 0,?_⟩
  intro a b z i hi
  obtain ⟨u,hu⟩ := rel a b z i hi
  exact ⟨u,(hM a b z i hi 0).symm.trans hu⟩

theorem S_4_3_raw_affine_section_v6_v1
    (cous : T_4_2_sky_arbitrary_cover_h1) (chart : T_4_3_sky_coord_chart)
    (co : T_4_3_sky_frame_const) (un : T_4_3_affine_coeff_unique)
    (lin : T_4_3_analytic_linear_observation_v4) (os : T_holo_osgood) :
    T_4_3_raw_affine_section_v6 := by
  intro ι Λ S hs E hE
  have hc : ∀ᶠ x in 𝓝 (0 : MPt), rCompat S x := hs.1.2.2.2.mono fun _ h => h.1
  have vis : ∀ᶠ x in 𝓝 (0 : MPt), Visible S x := by
    filter_upwards [chart ι _ _ _ _ _ _ hs.1] with x h
    intro a b z i hi
    exact ⟨(h _ _ _ _ hi).1,(h _ _ _ _ hi).2.differentiableAt (by decide)⟩

  have yes : ∀ᶠ x in 𝓝 (0 : MPt), ∃ c, Aff S x (E x) c := by
    filter_upwards [hc,vis,hE,hs.2.2.2.2.2.2.2.2] with x h v hx ht
    exact actual_coeff cous co hs h v (E x)
      ⟨hx.1,fun a b z i hi => (hx.2 a b z i hi).1⟩ ht
  let o := (0 : MPt)
  let D := Row S
  let Z (r : D) (x : MPt) := fun l => E x l r.a r.b r.z r.i
  let T (r : D) (x : MPt) := r4T S r.i (r4Coord S x r.a r.b r.z r.i)
  let Y (r : D) (x : MPt) := r4Y S r.i (r4Coord S x r.a r.b r.z r.i)
  let A (r : D) (x : MPt) (l : Fin 6) := minor (T r x) r.m r.n (Z r x l)
  let b (r : D) (x : MPt) := minor (T r x) r.m r.n (Y r x)
  let OK (x : MPt) := Aff S x (E x)
  have lift (r : D) (x : MPt) : DifferentiableAt ℂ (fun y : MPt => (y,r.z)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have near (r : D) : ∀ᶠ x in 𝓝 o, r4Sees S x r.a r.b r.z r.i :=
    (lift r o).continuousAt.eventually (vis.self_of_nhds _ _ _ _ r.hi).1
  have aT (r : D) : AnalyticAt ℂ (T r) o := by
    apply regular os
    filter_upwards [near r,vis] with x h hv
    have hdiff := (((hs.2.2.2.2.1.1 r.i).2.differentiableAt
      ((hs.1.1.1 _).mem_nhds (rIn hs.1.1 h))).comp (x,r.z)
        (hv _ _ _ _ h).2).comp x (lift r x)
    exact hdiff
  have aY (r : D) : AnalyticAt ℂ (Y r) o := by
    apply regular os
    filter_upwards [near r,vis] with x h hv
    have hdiff := (((hs.2.2.2.2.1.1 r.i).1.differentiableAt
      ((hs.1.1.1 _).mem_nhds (rIn hs.1.1 h))).comp (x,r.z)
        (hv _ _ _ _ h).2).comp x (lift r x)
    exact hdiff
  have aE (r : D) (l : Fin 6) : AnalyticAt ℂ (fun y => Z r y l) o := by
    apply regular os
    filter_upwards [near r,hE] with x h hx
    exact ((hx.2 _ _ _ _ h).2 l).comp x (lift r x)
  have aA (r : D) (l : Fin 6) : AnalyticAt ℂ (fun y => A r y l) o :=
    minor_hol (aE r l) (aT r) r.m r.n
  have ab (r : D) : AnalyticAt ℂ (b r) o := minor_hol (aY r) (aT r) _ _
  have rows (r : D) : ∀ᶠ y in 𝓝 o, ∀ c, OK y c → ∑ j, A r y j * c j = b r y := by
    filter_upwards [near r] with y hy
    intro c hc
    obtain ⟨u,hu⟩ := hc _ _ _ _ hy
    change (∑ l, c l • Z r y l) = Y r y + u • T r y at hu
    rw [show (∑ l, A r y l * c l) = _ from minor_eval (Z r y) c (T r y) r.m r.n,hu]
    simp only [b,minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have sep (c : R4V) (zero : ∀ r, ∑ j, A r o j * c j = 0) : c = 0 := by
    obtain ⟨d,hd⟩ := yes.self_of_nhds
    have hv := hE.self_of_nhds
    have unique := (un Λ ι _ _ _ _ _ _ _ _ _ _ _ hs).self_of_nhds (E o) hv.1
      (fun a b z i hi => (hv.2 a b z i hi).1)
    have nz (a b z i) (hi : r4Sees S o a b z i) :
        r4T S i (r4Coord S o a b z i) ≠ 0 :=
      hs.2.2.2.2.1.2.1 i _ (rIn hs.1.1 hi)
    have eq : c + d = d := by
      apply unique _ _ _ hd
      intro a b z i hi
      obtain ⟨u,hu⟩ := hd a b z i hi
      obtain ⟨v,hv⟩ := minor_dep (∑ j, c j • E o j a b z i) _ (nz a b z i hi) (by
        intro m n
        let r : D := ⟨a,b,z,i,hi,m,n⟩
        exact (minor_eval (Z r o) c (T r o) m n).symm.trans (zero r))
      refine ⟨u+v,?_⟩
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      change (∑ j, c j • E o j a b z i) + (∑ j, d j • E o j a b z i) = _
      rw [hv,hu,add_comm,add_assoc]
    exact add_right_cancel (eq.trans (zero_add d).symm)
  obtain ⟨X,hX,unique⟩ := lin o A b OK aA ab rows sep
  refine ⟨X,hX,?_⟩
  filter_upwards [yes,unique,hX.eventually_analyticAt] with x hx he hd
  obtain ⟨u,hu⟩ := hx
  refine ⟨hd.differentiableAt,fun c => ⟨fun h => ?_,fun h => (he c h).symm⟩⟩
  rw [h,he u hu]
  exact hu

end ProjectiveTwistorEinsteinGerms.Cards

end
