module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_fibrewise_cochain_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_product_cochain_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_chart_inverse_v5
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 3200000
set_option maxRecDepth 5300

private theorem ojc_spread {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : E} {z : F} {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] {f g : E × F → A}
    (hf : AnalyticAt ℂ f (p,z)) (hg : AnalyticAt ℂ g (p,z))
    (e : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 z, f (q,y) = g (q,y)) :
    ∀ᶠ u in 𝓝 (p,z), f u = g u := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hf.eventually_analyticAt hg.eventually_analyticAt)
  have cv : IsPreconnected (ball z δ) := (convex_ball _ _).isPreconnected
  have eq (q) (hq : q ∈ ball p δ) (h : ∀ᶠ y in 𝓝 z, f (q,y) = g (q,y)) :
      Set.EqOn (fun y => f (q,y)) (fun y => g (q,y)) (ball z δ) := by
    have hd (y : F) (hy : y ∈ ball z δ) : AnalyticAt ℂ f (q,y) ∧ AnalyticAt ℂ g (q,y) :=
      hb (show (q,y) ∈ ball (p,z) δ by rw [mem_ball,Prod.dist_eq];exact max_lt hq hy)
    have af : AnalyticOnNhd ℂ (fun y => f (q,y)) (ball z δ) := fun y hy =>
      (hd y hy).1.comp (analyticAt_const.prod analyticAt_id)
    have ag : AnalyticOnNhd ℂ (fun y => g (q,y)) (ball z δ) := fun y hy =>
      (hd y hy).2.comp (analyticAt_const.prod analyticAt_id)
    exact af.eqOn_of_preconnected_of_eventuallyEq ag cv (mem_ball_self hδ) h
  have pt : Tendsto (@Prod.fst E F) (𝓝 (p,z)) (𝓝 p) := continuousAt_fst
  filter_upwards [pt.eventually e,ball_mem_nhds (p,z) hδ] with u he hu
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hu
  exact eq u.1 hu.1 he hu.2


private theorem biq_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem biq_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := biq_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem biq_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 := biq_atlasSame_inChart hA h1 hj
  exact ⟨h2.1, h2.2⟩

private theorem six_eq {X : Type} [TopologicalSpace X] {x : X} {a b : X → ℂ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (he : a x = b x) (hn : b x ≠ 0) :
    ∀ᶠ t in 𝓝 x, a t ^ 6 = b t ^ 6 → a t = b t := by
  have h₁ : ContinuousAt (fun t => a t ^ 3 + b t ^ 3) x := (ha.pow 3).add (hb.pow 3)
  have h₂ : ContinuousAt (fun t => a t ^ 2 + a t * b t + b t ^ 2) x :=
    ((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)
  have n₁ : a x ^ 3 + b x ^ 3 ≠ 0 := by
    rw [he,← two_mul]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have n₂ : a x ^ 2 + a x * b x + b x ^ 2 ≠ 0 := by
    rw [he,show b x ^ 2 + b x * b x + b x ^ 2 = 3 * b x ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  filter_upwards [h₁.eventually_ne n₁,h₂.eventually_ne n₂] with t ht hs
  intro eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a t - b t) *
      ((a t ^ 2 + a t * b t + b t ^ 2) * (a t ^ 3 + b t ^ 3)) = 0 by
        linear_combination eq)).resolve_right
  exact mul_ne_zero hs ht

private theorem ojc_slice {E F : Type} {P : E → Prop} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : E} {z : F} {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] {f g : E × F → A}
    (hf : AnalyticAt ℂ f (p,z)) (hg : AnalyticAt ℂ g (p,z))
    (e : ∀ᶠ q in 𝓝 p, P q → ∀ᶠ y in 𝓝 z, f (q,y) = g (q,y)) :
    ∀ᶠ u in 𝓝 (p,z), P u.1 → f u = g u := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hf.eventually_analyticAt hg.eventually_analyticAt)
  have cv : IsPreconnected (ball z δ) := (convex_ball _ _).isPreconnected
  have eq (q) (hq : q ∈ ball p δ) (h : ∀ᶠ y in 𝓝 z, f (q,y) = g (q,y)) :
      Set.EqOn (fun y => f (q,y)) (fun y => g (q,y)) (ball z δ) := by
    have hd (y : F) (hy : y ∈ ball z δ) : AnalyticAt ℂ f (q,y) ∧ AnalyticAt ℂ g (q,y) :=
      hb (show (q,y) ∈ ball (p,z) δ by rw [mem_ball,Prod.dist_eq];exact max_lt hq hy)
    have af : AnalyticOnNhd ℂ (fun y => f (q,y)) (ball z δ) := fun y hy =>
      (hd y hy).1.comp (analyticAt_const.prod analyticAt_id)
    have ag : AnalyticOnNhd ℂ (fun y => g (q,y)) (ball z δ) := fun y hy =>
      (hd y hy).2.comp (analyticAt_const.prod analyticAt_id)
    exact af.eqOn_of_preconnected_of_eventuallyEq ag cv (mem_ball_self hδ) h
  have pt : Tendsto (@Prod.fst E F) (𝓝 (p,z)) (𝓝 p) := continuousAt_fst
  filter_upwards [pt.eventually e,ball_mem_nhds (p,z) hδ] with u he hu
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hu
  exact fun h => eq u.1 hu.1 (he h) hu.2



private theorem co_reverse {u v A B a b d e : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : v * a = b * u) (hd : A - u ^ 6 * B = a ^ 6 * e - d) :
    u⁻¹ ^ 6 * A - B = b ^ 6 * (v⁻¹ ^ 6 * e) - u⁻¹ ^ 6 * d := by
  have he : u⁻¹ * a = b * v⁻¹ := by
    field_simp
    linear_combination h
  have e₁ := congrArg (fun x : ℂ => x ^ 6) he
  simp only [mul_pow] at e₁
  calc
    _ = u⁻¹ ^ 6 * (A - u ^ 6 * B) := by
      rw [mul_sub,← mul_assoc,← mul_pow,inv_mul_cancel₀ hu,one_pow,one_mul]
    _ = _ := by rw [hd,mul_sub,← mul_assoc,e₁,mul_assoc]

private abbrev ProdY (k : ℕ) := GenerationParam k × (Fin 3 → ℂ)

set_option maxHeartbeats 7200000 in
theorem S_7_4_product_cochain_forms_v5_v1
    (hFibre : T_7_4_fibrewise_cochain_forms_v5) (hInv : T_7_4_joint_chart_inverse_v5) :
    T_7_4_product_cochain_forms_v5 := by
  intro k ι Ω U W l g hW hU hsub hg hd hw Z hn E' ρ' R' r' ε' H' Γ' ψ hnZ hcomp G
    hsplit p hp hψ hcen X hX hfix hκ hH hform
  obtain ⟨B,m,hX₀,hB,hcal,r,F,b,V,hr,hV,hcv,hF,hb,R,hRa,hRe,hc,hread₀,hfd⟩ :=
    hFibre W l g hW hU hsub hg hd hw Z hn E' ρ' R' r' ε' H' Γ'
      (fun q => e1CurvedContour2Chart (hn q) (E' q) (H' q) (Γ' q) ((Z q).β false true))
      hnZ hcomp (fun _ _ => EventuallyEq.rfl) p hp X hX hfix
  have hread : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
      ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i := by
    filter_upwards [hψ,hread₀] with q hq e
    filter_upwards [hq,e] with x hx he
    exact fun i => (congrFun hx i).trans (he i)
  refine ⟨B,m,hX₀,hB,hcal,r,F,b,V,hr,hV,hcv,hF,hb,R,hRa,hRe,hc,hread,?_⟩
  intro hit Y Yc
  obtain ⟨δ,hδ,hδr,_,hJ,v,hv,_,hsp,ha,_⟩ := hsplit p hp r F hr hF hread
  refine ⟨δ,v,hδ,hJ,hv,hsp,?_⟩
  intro D d
  have anHit (a : Bool) (u : GenerationParam k × (Fin 3 → ℂ)) :
      AnalyticAt ℂ (fun t : GenerationParam k × (Fin 3 → ℂ) =>
        ((t.1,(e1AlphaSection a t.2).1),(e1AlphaSection a t.2).2)) u := by
    have co (j : Fin 3) : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => u.2 j) u :=
      ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
    have h₁ : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (e1AlphaSection a u.2).1) u := by
      refine AnalyticAt.pi ?_
      rintro ⟨i,j⟩
      cases a <;> fin_cases i <;> fin_cases j <;>
        first | exact analyticAt_const | exact co 0 | exact co 1
    have h₂ : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (e1AlphaSection a u.2).2) u := by cases a <;> exact co 2
    exact (analyticAt_fst.prod h₁).prod h₂
  have op : IsOpen (e1QuotientBox δ (11/10 : ℝ)) :=
    (isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (1 : Fin 3)).norm continuous_const).inter
        (isOpen_lt (continuous_apply (2 : Fin 3)).norm continuous_const))
  have props (a i) : IsOpen (D a i) ∧
      AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => Yc a i u.1 u.2) (D a i) ∧
      AnalyticOnNhd ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => R a i (hit a u.1 u.2)) (D a i) ∧
      AnalyticOnNhd ℂ (d a i) (D a i) ∧
      ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ u ∈ C, ‖d a i u‖ ≤ M := by
    have ct : Continuous (fun u : GenerationParam k × (Fin 3 → ℂ) => hit a u.1 u.2) :=
      continuous_iff_continuousAt.mpr (fun u => (anHit a u).continuousAt)
    refine ⟨(isOpen_ball.prod op).inter ((hV a i).1.preimage ct),?_,?_,
      ha a (b a i) (V a i) (hV a i).1 (hb a i)⟩
    · intro u hu
      exact ((hRa a i).1 _ hu.2).comp (f := fun u : GenerationParam k × (Fin 3 → ℂ) =>
        hit a u.1 u.2) (anHit a u)
    · intro u hu
      exact ((hRa a i).2 _ hu.2).comp (f := fun u : GenerationParam k × (Fin 3 → ℂ) =>
        hit a u.1 u.2) (anHit a u)
  refine ⟨props,?_,?_⟩
  · intro a u h
    have hnorm : ‖(e1AlphaSection a u.2).1‖ < δ := by
      rw [pi_norm_lt_iff hδ]
      intro idx
      rcases idx with ⟨i,j⟩
      cases a <;> fin_cases i <;> fin_cases j <;>
        simp [e1AlphaSection,e1AlphaMkPoint,h.2.1,h.2.2.1,hδ]
    have hz : (e1AlphaSection a u.2).2 = u.2 2 := by cases a <;> rfl
    have hm : (u.1,(e1AlphaSection a u.2).1) ∈ ball (p,(0 : MPt)) r := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le h.1 hδr) (lt_of_lt_of_le (mem_ball_zero_iff.mpr hnorm) hδr)
    obtain ⟨i,hi⟩ := hcv a _ hm _ (show ‖(e1AlphaSection a u.2).2‖ < 4/3 by
      rw [hz]
      exact lt_trans h.2.2.2 (by norm_num : (11/10 : ℝ) < 4/3))
    exact ⟨i,h,hi⟩

  intro N
  classical
  have hfd' := (hfd.and (ball_mem_nhds p hδ)).mono (fun q hq => hq.1 v (by
    filter_upwards [ball_mem_nhds (0 : MPt) hδ] with x hx
    refine ⟨?_,hsp (q,x) ⟨hq.2,hx⟩⟩
    intro a
    exact (hv a).differentiableOn.comp
      ((differentiableOn_const (q,x)).prodMk differentiableOn_id)
      (fun _ hw => ⟨⟨hq.2,hx⟩,hw⟩)))
  let F₀ := fun a i (u : ProdY k) => Yc a i u.1 u.2
  let F₁ := fun a i (u : ProdY k) => (u.1,F₀ a i u)
  let c := fun a i (t : GenerationParam k × ℂ) => (W t.1).κ a t.2 i
  let w := fun (t : GenerationParam k × ℂ) => (t.1,(![0,0,t.2] : Fin 3 → ℂ))
  have cw : Continuous w := continuous_fst.prodMk (continuous_pi fun j => by
    fin_cases j <;> first | exact continuous_snd | exact continuous_const)
  have hi0 (a i z) (hz : ‖z‖ ≤ (1 : ℝ)) (hi : (p,![0,0,z]) ∈ D a i) :
      AnalyticAt ℂ (c a i) (p,z) ∧ c a i (p,z) ≠ 0 := by
    have h := hfd'.self_of_nhds.2.1 a i z hz hi.2
    have hc : AtlasInChart (W p).O ((W p).ℓ 0 a z) i := by
      rw [← h.1]; exact (hV a i).2 _ hi.2
    refine ⟨(hW.2.2.2 a i).2 _ ⟨hsub hp,hc⟩,?_⟩
    intro h₀
    apply h.2.2.self_of_nhds.2.1
    exact h.2.1.trans ((congrArg (·⁻¹) h₀).trans inv_zero)
  have chart (a i z) (hz : ‖z‖ ≤ (1 : ℝ)) (hi : (p,![0,0,z]) ∈ D a i) :=
    hInv p ![0,0,z] (F₀ a i) (fun q => (c a i (q,z))⁻¹)
      (fun u => R a i (hit a u.1 u.2)) (d a i)
      (fun u => (Z u.1).aK a u.2) (fun u => (W u.1).aK i (F₀ a i u))
      (fun u => (Z u.1).τ a u.2) (fun u => (W u.1).τ i (F₀ a i u)) (N a i)
      ((props a i).2.1 _ hi)
      (by
        obtain ⟨hc,hn⟩ := hi0 a i z hz hi
        exact (hc.fun_inv hn).comp (f := fun q => (q,z)) (analyticAt_id.prod analyticAt_const))
      ((props a i).2.2.1 _ hi) ((props a i).2.2.2.1 _ hi) (hform a z hz).2.1
      (by
        have hA := (hW.1.2.1 p (hsub hp)).1.1
        have h₀ : F₀ a i (p,![0,0,z]) ∈ (W p).U i :=
          (hA.2.1 i _).2 (hA.2.2.2.2.1 _ _ ((hV a i).2 _ hi.2))
        exact ((hW.2.1 i).2.1 _ ⟨hsub hp,h₀⟩).comp (f := F₁ a i)
          (analyticAt_fst.prod ((props a i).2.1 _ hi)))
      (by
        have hA := (hnZ p hp).2.2.2.2.2.2.2.1.1.1
        exact (hA.2.2.2.2.2.1 a).2 _ (hform a z hz).2.2.self_of_nhds.1)
      (hform a z hz).1
      (by
        have hA := (hW.1.2.1 p (hsub hp)).1.1
        have h₀ : F₀ a i (p,![0,0,z]) ∈ (W p).U i :=
          (hA.2.1 i _).2 (hA.2.2.2.2.1 _ _ ((hV a i).2 _ hi.2))
        exact ((hW.2.1 i).2.2 _ ⟨hsub hp,h₀⟩).comp (f := F₁ a i)
          (analyticAt_fst.prod ((props a i).2.1 _ hi)))
      (by
        have hf := (hform a z hz).2.2
        obtain ⟨r,hr,h₀⟩ := Metric.mem_nhds_iff.mp (inter_mem hf ((props a i).1.eventually_mem hi))
        filter_upwards [hfd',ball_mem_nhds p hr] with q hq hq'
        have he (y) (hy : y ∈ ball (![0,0,z] : Fin 3 → ℂ) r) :=
          h₀ (show (q,y) ∈ ball (p,![0,0,z]) r by rw [mem_ball,Prod.dist_eq]; exact max_lt hq' hy)
        have hc := hq.2.1 a i z hz (he _ (mem_ball_self hr)).2.2
        refine ⟨hc.2.1,?_⟩
        filter_upwards [hc.2.2,ball_mem_nhds (![0,0,z] : Fin 3 → ℂ) hr] with y hy hy'
        obtain ⟨hd,hn,hr₀,ha,ht,_⟩ := hy
        obtain ⟨_,ht',ha'⟩ := (he y hy').1
        exact ⟨hd,hn,hr₀,ha.trans (congrArg (_ * ·) ha'.symm),
          fun j => (ht j).trans (congrArg (_ * ·) (ht' j).symm)⟩)

  choose! Λ Inv P Q ch using chart
  have basic (a i z) (hz : ‖z‖ ≤ (1 : ℝ)) (hi : (p,![0,0,z]) ∈ D a i) :
      AnalyticAt ℂ (Λ a i z) (p,![0,0,z]) ∧
      (∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ), Λ a i z (q,y) = N a i q y) ∧
      ∀ᶠ u in 𝓝 ((p,![0,0,z]) : ProdY k), Λ a i z u ≠ 0 ∧ Λ a i z u ^ 6 = R a i (hit a u.1 u.2) := by
    obtain ⟨hN,ho,hm,_,_,_,_,_,_,_,ha,_,_,_,_,hfr⟩ := ch a i z hz hi
    exact ⟨ha _ hm,hN,(ho.eventually_mem hm).mono fun u hu => ⟨(hfr u hu).1,(hfr u hu).2.1⟩⟩
  refine ⟨Λ,?_,?_,?_,?_⟩
  · intro a i z hz hi
    let K := fun u : (GenerationParam k × MPt) × ℂ => (u.1.1,H' u.1.1 a (u.1.2,u.2))
    let M := fun u : (GenerationParam k × MPt) × ℂ =>
      atlasCoord (W u.1.1).φ ((W u.1.1).ℓ (X u.1) a (spinMobius (B u.1) a u.2)) i
    let t : (GenerationParam k × MPt) × ℂ := ((p,0),z)
    have he := (hnZ p hp).2.2.2.2.2.2.1
    have he₀ := (he.2.2.2.2.2.2.2.2.2.1 a z (mem_ball_zero_iff.mpr (by linarith))).1
    have ht : K t = (p,![0,0,z]) := Prod.ext rfl he₀
    have hv₀ : t ∈ V a i := by
      have h₀ : e1AlphaSection a ![0,0,z] = (0,z) := by
        apply Prod.ext
        · funext j; rcases j with ⟨j,k⟩
          cases a <;> fin_cases j <;> fin_cases k <;> rfl
        · cases a <;> rfl
      have h₁ : hit a p ![0,0,z] = t := by dsimp only [hit]; rw [h₀]
      exact h₁ ▸ (show hit a p ![0,0,z] ∈ V a i from hi.2)
    have hK : AnalyticAt ℂ K t := (analyticAt_fst.comp analyticAt_fst).prod (hH a z hz)
    have hi' : K t ∈ D a i := ht.symm ▸ hi
    let r := fun u : (GenerationParam k × ℂ) × MPt => ((u.1.1,u.2),u.1.2)
    let r' := fun u : (GenerationParam k × MPt) × ℂ => ((u.1.1,u.2),u.1.2)
    have hr₀ : AnalyticAt ℂ r ((p,z),0) :=
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod (analyticAt_snd.comp analyticAt_fst)
    have hr₁ : Continuous r' :=
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)
    have hM : AnalyticAt ℂ M t := (hRa a i).1 _ hv₀
    have hF₀ : AnalyticAt ℂ (F₀ a i) (K t) := (props a i).2.1 _ hi'
    have hMr : AnalyticAt ℂ (fun u => M (r u)) ((p,z),0) := hM.comp_of_eq hr₀ rfl
    have hKr : AnalyticAt ℂ (fun u => K (r u)) ((p,z),0) := hK.comp_of_eq hr₀ rfl
    have hYr : AnalyticAt ℂ (fun u => F₀ a i (K (r u))) ((p,z),0) := hF₀.comp_of_eq hKr rfl
    have heq := ojc_slice (p := (p,z)) (z := (0 : MPt)) (P := fun q : GenerationParam k × ℂ => ‖q.2‖ ≤ 1)
      (f := fun u => M (r u)) (g := fun u => F₀ a i (K (r u)))
      hMr hYr
      (by
        have hf : Tendsto (@Prod.fst (GenerationParam k) ℂ) (𝓝 (p,z)) (𝓝 p) := continuousAt_fst
        have h0 : Continuous (fun q : GenerationParam k × ℂ => ((q.1,(0:MPt)),q.2)) :=
          (continuous_fst.prodMk continuous_const).prodMk continuous_snd
        filter_upwards [hf.eventually hfd',hf.eventually (hU.eventually_mem hp),
          (h0.continuousAt (x := (p,z))).tendsto.eventually ((hV a i).1.eventually_mem hv₀)] with q hq hq' hq₀
        intro hn
        have hq₁ : Continuous (fun x : MPt => ((q.1,x),q.2)) :=
          (continuous_const.prodMk continuous_id).prodMk continuous_const
        filter_upwards [hq.1 a q.2 hn,
          (hq₁.continuousAt (x := (0:MPt))).tendsto.eventually ((hV a i).1.eventually_mem hq₀)] with x hx hx'
        exact (biq_atlasSame_inChart (hW.1.2.1 q.1 (hsub hq')).1.1 hx ((hV a i).2 _ hx')).2.symm)
    have hh : Tendsto r' (𝓝 t) (𝓝 ((p,z),0)) := hr₁.continuousAt
    filter_upwards [(hV a i).1.eventually_mem hv₀,
      hK.continuousAt.tendsto.eventually ((props a i).1.eventually_mem hi'),hh.eventually heq] with u hu hv he
    exact fun h => ⟨hu,hv,he h⟩
  · intro a i z hz hi
    obtain ⟨hRt,hN,h6⟩ := basic a i z hz hi
    refine ⟨?_,hN,?_⟩
    · obtain ⟨hc,hnz⟩ := hi0 a i z hz hi
      have hf : Tendsto (@Prod.fst (GenerationParam k) ℂ) (𝓝 (p,z)) (𝓝 p) := continuousAt_fst
      have hw : Tendsto w (𝓝 (p,z)) (𝓝 ((p,![0,0,z]) : ProdY k)) := cw.continuousAt
      have he := six_eq (x := (p,z)) (a := fun t => Λ a i z (w t)) (b := fun t => (c a i t)⁻¹)
        (hRt.continuousAt.tendsto.comp hw)
        (hc.continuousAt.inv₀ hnz)
        (hN.self_of_nhds.self_of_nhds.trans (hfd'.self_of_nhds.2.1 a i z hz hi.2).2.1)
        (inv_ne_zero hnz)
      filter_upwards [he,hf.eventually hfd',hw.eventually ((props a i).1.eventually_mem hi),
        hw.eventually h6,hf.eventually hκ,hc.continuousAt.eventually_ne hnz] with t h h' h₀ h₁ h₂ h₃
      intro ht
      have eq := h'.2.1 a i t.2 ht h₀.2
      have e := h (h₁.2.trans (eq.2.2.self_of_nhds.2.2.1.trans (congrArg (· ^ 6) eq.2.1)))
      exact ⟨eq.1,(h₂ a t.2 ht).trans ((inv_mul_cancel₀ h₃).symm.trans
        (congrArg (· * c a i t) e.symm))⟩
    obtain ⟨_,hop,hmp,hoq,hmq,hf,hg,hli,hri,hφ,hRt',hd,hI,hI₁,hI₂,he⟩ := ch a i z hz hi
    let g := fun u : ProdY k => (u.1,Inv a i z u)
    obtain ⟨M,hM,ho,hm⟩ := _root_.mem_nhds_iff.mp (((props a i).1.eventually_mem hi).and
      ((hform a z hz).2.2.and (hop.eventually_mem hmp)))
    let Q₀ := Q a i z ∩ g ⁻¹' M
    have hoQ : IsOpen Q₀ := isOpen_iff_mem_nhds.mpr fun u hu =>
      inter_mem (hoq.mem_nhds hu.1) ((analyticAt_fst.prod (hI u hu.1)).continuousAt.preimage_mem_nhds
        (ho.mem_nhds hu.2))
    have hM' : M ⊆ P a i z := fun _ h => (hM h).2.2
    have hf₀ : MapsTo (F₁ a i) M Q₀ := fun u h => ⟨hf (hM' h),
      show g (F₁ a i u) ∈ M by rw [show g (F₁ a i u) = u from hli (hM' h)]; exact h⟩
    refine ⟨Inv a i z,M,Q₀,ho,hm,hoQ,hf₀ hm,hf₀,fun _ h => h.2,
      fun _ h => hli (hM' h),fun _ h => hri h.1,hφ.mono hM',hRt'.mono hM',hd.mono hM',
      hI.mono inter_subset_left,hI₁.mono inter_subset_left,hI₂.mono inter_subset_left,?_⟩
    intro u hu
    have hu' := hM hu
    have hA := (hW.1.2.1 u.1 (hsub (hJ hu'.1.1.1))).1.1
    exact ⟨hu'.1,hu'.2.1.1,(hA.2.1 i _).2 (hA.2.2.2.2.1 _ _ ((hV a i).2 _ hu'.1.2)),
      he u (hM' hu)⟩

  · intro a i j z hz hi hj
    let y : Fin 3 → ℂ := ![0,0,z]
    let A := Λ a i z
    let B := Λ a j z
    let φ := F₁ a i
    let L := fun u : ProdY k => (W u.1).lam i j u.2
    let C := fun u : ProdY k => (W u.1).β i j u.2
    obtain ⟨hA,hAi,hA₆⟩ := basic a i z hz hi
    obtain ⟨hB,hBj,hB₆⟩ := basic a j z hz hj
    have dom := ((props a i).1.eventually_mem hi).and ((props a j).1.eventually_mem hj)
    have tr : ∀ᶠ u in 𝓝 (p,y), Yc a i u.1 u.2 ∈ (W u.1).O i j ∧
        (W u.1).φ i j (Yc a i u.1 u.2) = Yc a j u.1 u.2 := by
      filter_upwards [dom] with u h
      exact biq_atlasInChart_transition (hW.1.2.1 u.1 (hsub (hJ h.1.1.1))).1.1
        ((hV a i).2 _ h.1.2) ((hV a j).2 _ h.2.2)
    have xy : ∀ᶠ q in 𝓝 p, ∀ᶠ w in 𝓝 y,
        B (q,w) = L (φ (q,w)) * A (q,w) ∧
        0 - A (q,w) ^ 6 * C (φ (q,w)) = d a j (q,w) - d a i (q,w) := by
      obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp dom
      filter_upwards [hfd',hAi,hBj,ball_mem_nhds p hr] with q h h₁ h₂ hq
      have hd (w) (hw : w ∈ ball y r) :=
        hr' (show (q,w) ∈ ball (p,y) r by rw [mem_ball,Prod.dist_eq]; exact max_lt hq hw)
      filter_upwards [(h.2.1 a i z hz (hd y (mem_ball_self hr)).1.2).2.2,h₁,h₂,
        ball_mem_nhds y hr] with w hw e₁ e₂ hw'
      change A (q,w) = _ at e₁
      change B (q,w) = _ at e₂
      rw [e₁,e₂]
      exact hw.2.2.2.2.2 j (hd w hw').2.2
    have hφ : AnalyticAt ℂ φ (p,y) := analyticAt_fst.prod ((props a i).2.1 _ hi)
    have hL := ((hW.2.2.1 i j).2.2.1 _ ⟨hsub hp,tr.self_of_nhds.1⟩).comp (f := φ) hφ
    have hC := ((hW.2.2.1 i j).2.2.2 _ ⟨hsub hp,tr.self_of_nhds.1⟩).comp (f := φ) hφ
    have e₁ := ojc_spread hB (hL.mul hA) (xy.mono fun _ h => h.mono fun _ e => e.1)
    have e₂ := ojc_spread ((analyticAt_const (v := (0 : ℂ))).sub ((hA.pow 6).mul hC))
      (((props a j).2.2.2.1 _ hj).sub ((props a i).2.2.2.1 _ hi))
      (xy.mono fun _ h => h.mono fun _ e => e.2)
    filter_upwards [dom,tr,e₁,e₂,hA₆,hB₆] with u h ht he₁ he₂ ha hb
    have eq := co_reverse (a := 1) (A := 0) (B := C (φ u)) (d := d a i u) (e := d a j u)
      (b := L (φ u)) ha.1 hb.1 (by rw [mul_one];exact he₁) (by rw [one_pow,one_mul];exact he₂)
    rw [mul_zero] at eq
    exact ⟨h.1,h.2,ht.1,ht.2,he₁,he₂,eq⟩
  intro z hz i j hi hj
  let y₀ : Fin 3 → ℂ := ![0,0,z]
  let y₁ : Fin 3 → ℂ := ![0,0,z⁻¹]
  let f := fun w : GenerationParam k × (Fin 3 → ℂ) => (Z w.1).φ false true w.2
  let t := fun w : GenerationParam k × (Fin 3 → ℂ) => (w.1,f w)
  let Y₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc false i u.1 u.2
  let Y₁ := fun u : GenerationParam k × (Fin 3 → ℂ) => Yc true j u.1 u.2
  let X₀ := fun u : GenerationParam k × (Fin 3 → ℂ) => (u.1,Y₀ u)
  let L := fun u : GenerationParam k × (Fin 3 → ℂ) => R false i (hit false u.1 u.2)
  let T := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).lam false true u.2
  let BB := fun u : GenerationParam k × (Fin 3 → ℂ) => (Z u.1).β false true u.2
  let cm := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).β i j u.2
  let cf := fun u : GenerationParam k × (Fin 3 → ℂ) => (W u.1).φ i j u.2
  obtain ⟨hf,hT,hBB,hO⟩ := hcen z hz
  have ht : AnalyticAt ℂ t (p,y₀) := analyticAt_fst.prod hf
  have ht₀ : t (p,y₀) = (p,y₁) := by
    have hE := (hnZ p hp).2.2.2.2.2.2.1
    exact Prod.ext rfl (hE.2.2.2.2.2.2.2.2.2.2 z (by rw [hz];norm_num) (by rw [hz];norm_num)).2
  have hj₀ : t (p,y₀) ∈ D true j := ht₀.symm ▸ hj
  have hDom : ∀ᶠ u in 𝓝 (p,y₀), u.1 ∈ U ∧ u.2 ∈ (Z u.1).O false true ∧
      u ∈ D false i ∧ t u ∈ D true j := by
    have hn' : Tendsto (@Prod.fst (GenerationParam k) (Fin 3 → ℂ)) (𝓝 (p,y₀)) (𝓝 p) :=
      continuousAt_fst
    filter_upwards [hn'.eventually (hU.eventually_mem hp),hO,(props false i).1.eventually_mem hi,
      ht.continuousAt.tendsto.eventually ((props true j).1.eventually_mem hj₀)] with u hu hzo h1 h2
    exact ⟨hu,hzo,h1,h2⟩
  have hz' : ‖z⁻¹‖ ≤ (1 : ℝ) := by simp [hz]
  obtain ⟨ha₀,hN₀,ha₆⟩ := basic false i z hz.le hi
  obtain ⟨ha₁,hN₁,hb₆⟩ := basic true j z⁻¹ hz' hj
  let A := Λ false i z
  let B' := Λ true j z⁻¹
  let cmL := fun u : ProdY k => (W u.1).lam i j u.2
  have hB0 : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 y₀,
      Y₀ (q,y) ∈ (W q).O i j ∧
      cf (X₀ (q,y)) = Y₁ (t (q,y)) ∧
      B' (t (q,y)) * T (q,y) = cmL (X₀ (q,y)) * A (q,y) ∧
      BB (q,y) - L (q,y) * cm (X₀ (q,y)) =
        T (q,y)^6 * d true j (t (q,y)) - d false i (q,y) := by
    obtain ⟨η,hη,hST⟩ := Metric.mem_nhds_iff.mp hDom
    filter_upwards [hfd',hN₀,hN₁,hU.eventually_mem hp,ball_mem_nhds p hη] with q hq h₀ h₁ hqu hqS
    have hh := hq.2.2 z hz
    have hE := (hnZ q hqu).2.2.2.2.2.2.1
    have hz₀ := hE.2.2.2.2.2.2.2.2.2.2 z (by rw [hz];norm_num) (by rw [hz];norm_num)
    have hφ := (hE.2.2.2.2.1.2.2.2.1 false true).continuousOn.continuousAt
      ((hE.2.2.2.2.1.2.1 false true).1.mem_nhds hz₀.1)
    have he : Tendsto ((Z q).φ false true) (𝓝 y₀) (𝓝 y₁) := by
      change Tendsto _ (𝓝 (![0,0,z] : Fin 3 → ℂ)) (𝓝 (![0,0,z⁻¹] : Fin 3 → ℂ))
      rw [← hz₀.2]
      exact hφ
    filter_upwards [hh,ball_mem_nhds y₀ hη,h₀,he.eventually h₁] with y hy hy' h₀' h₁'
    have hxy : (q,y) ∈ D false i ∧ t (q,y) ∈ D true j :=
      (hST (show (q,y) ∈ ball (p,y₀) η by rw [mem_ball,Prod.dist_eq];exact max_lt hqS hy')).2.2
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hy.2 i j hxy.1.2 hxy.2.2
    change A (q,y) = _ at h₀'
    change B' (t (q,y)) = _ at h₁'
    rw [h₀',h₁']
    exact ⟨h₁,h₂,h₃,h₄⟩
  let Tdom := {z : GenerationParam k × (Fin 3 → ℂ) | z.1 ∈ Ω ∧ z.2 ∈ (W z.1).O i j}
  have h₀ : X₀ (p,y₀) ∈ Tdom := ⟨hsub hp,hB0.self_of_nhds.self_of_nhds.1⟩
  have hX₀ : AnalyticAt ℂ X₀ (p,y₀) :=
    analyticAt_fst.prod ((props false i).2.1 _ hi)
  obtain ⟨ho,hcf,hcmL,hcm⟩ := hW.2.2.1 i j
  have e₁ := ojc_spread
    (f := fun u => cf (X₀ u)) (g := fun u => Y₁ (t u))
    ((hcf _ h₀).comp (f := X₀) hX₀) (((props true j).2.1 _ hj₀).comp (f := t) ht)
    (hB0.mono (fun _ h => h.mono (fun _ e => e.2.1)))
  have e₂ := ojc_spread
    (f := fun u => BB u - L u * cm (X₀ u))
    (g := fun u => T u ^ 6 * d true j (t u) - d false i u)
    (hBB.sub (((props false i).2.2.1 _ hi).mul ((hcm _ h₀).comp (f := X₀) hX₀)))
    (((hT.pow 6).mul (((props true j).2.2.2.1 _ hj₀).comp (f := t) ht)).sub
      ((props false i).2.2.2.1 _ hi))
    (hB0.mono (fun _ h => h.mono (fun _ e => e.2.2.2)))
  have ha₁' : AnalyticAt ℂ B' (t (p,y₀)) := ht₀.symm ▸ ha₁
  have e₃ := ojc_spread ((ha₁'.comp (f := t) ht).mul hT)
    (((hcmL _ h₀).comp (f := X₀) hX₀).mul ha₀)
    (hB0.mono fun _ h => h.mono fun _ e => e.2.2.1)
  have th : Tendsto t (𝓝 (p,y₀)) (𝓝 (p,y₁)) := by rw [← ht₀]; exact ht.continuousAt
  filter_upwards [hDom,hX₀.continuousAt.tendsto.eventually (ho.eventually_mem h₀),
    e₁,e₂,e₃,ha₆,th.eventually hb₆] with u hu hm e1 e2 e3 h1 h2
  have e₄ : BB u - A u ^ 6 * cm (X₀ u) = T u ^ 6 * d true j (t u) - d false i u := by
    rw [show A u ^ 6 = L u from h1.2]; exact e2
  exact ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hm.2,e1,e3,e₄,co_reverse h1.1 h2.1 e3 e₄⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
