module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_whole_sky_stars_v5
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology Metric

private lemma cs_eq {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    (a ≠ b → z ≠ 0) ∧ p1FactorCoord a b z = w := by
  rcases h with ⟨h,rfl⟩|⟨h,hz,rfl⟩
  · exact ⟨fun e => (e h).elim,by simp [p1FactorCoord,h]⟩
  · exact ⟨fun _ => hz,by simp [p1FactorCoord,h]⟩

private lemma cs_fact {a b : Bool} {z : ℂ} (h : a ≠ b → z ≠ 0) :
    P1Same a z b (p1FactorCoord a b z) := by
  by_cases e : a = b
  · exact .inl ⟨e,by simp [p1FactorCoord,e]⟩
  exact .inr ⟨e,h e,by simp [p1FactorCoord,e]⟩

private lemma cs_comp {a b c : Bool} {x y z : ℂ} (h : P1Same a x b y)
    (g : P1Same b y c z) : P1Same a x c z := by
  rcases h with ⟨rfl,rfl⟩|⟨e,hx,rfl⟩
  · exact g
  rcases g with ⟨rfl,rfl⟩|⟨f,_,rfl⟩
  · exact .inr ⟨e,hx,rfl⟩
  exact .inl ⟨by cases a <;> cases b <;> cases c <;> simp_all, by simp⟩

private lemma cs_near {a b : Bool} {x : ℂ} (h : a ≠ b → x ≠ 0) :
    ContinuousAt (p1FactorCoord a b) x ∧
    ∀ᶠ z in 𝓝 x, P1Same a z b (p1FactorCoord a b z) := by
  by_cases e : a = b
  · have he : p1FactorCoord a b = (id : ℂ → ℂ) := funext fun _ => ite_eq_left e
    exact ⟨by rw [he]; exact continuousAt_id,
      Eventually.of_forall fun _ => cs_fact fun g => (g e).elim⟩
  refine ⟨?_, (eventually_ne_nhds (h e)).mono fun _ hx => cs_fact fun _ => hx⟩
  have he : p1FactorCoord a b = (fun w : ℂ => w⁻¹) := funext fun _ => ite_eq_right e
  rw [he]
  exact continuousAt_id.inv₀ (h e)

private lemma cs_ball (a : Bool) (x : ℂ) :
    ∃ (b : Bool) (y : ℂ), P1Same a x b y ∧ ‖y‖ ≤ 1 := by
  by_cases h : ‖x‖ ≤ 1
  · exact ⟨a,x,.inl ⟨rfl,rfl⟩,h⟩
  have hx : x ≠ 0 := by intro e; simp [e] at h
  refine ⟨!a,x⁻¹,.inr ⟨by cases a <;> decide,hx,rfl⟩,?_⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (le_of_not_ge h)

private lemma cs_closed {X : Type} [TopologicalSpace X] (a b : Bool)
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {p | P1Same a (f p) b (g p)} := by
  by_cases e : a = b
  · simpa [P1Same,e] using isClosed_eq hf hg
  have he : {p | P1Same a (f p) b (g p)} = {p | f p * g p = 1} := by
    ext p
    change P1Same _ _ _ _ ↔ _ = _
    constructor
    · rintro (⟨h,_⟩|⟨_,hz,w⟩)
      · exact (e h).elim
      rw [w,mul_inv_cancel₀ hz]
    intro ht
    have h0 : f p ≠ 0 := by intro h; simp [h] at ht
    exact .inr ⟨e,h0,by rw [← mul_right_inj' h0,ht,mul_inv_cancel₀ h0]⟩
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private lemma cs_symm {a b : Bool} {x y : ℂ} (h : P1Same a x b y) : P1Same b y a x := by
  rcases h with ⟨rfl,rfl⟩|⟨e,hx,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨Ne.symm e,inv_ne_zero hx,by simp⟩


private lemma cs_sub_ball {E : Type} [NormedAddCommGroup E] (p : E) (u : H3ModQ)
    (γ : P1P1Chart) (β : P1P1Chart) (w : ℂ × ℂ)
    (e : P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1))
    {d : ℝ} (hd : 0 < d) :
    ∃ U : Set (E × (ℂ × ℂ)), IsOpen U ∧ (p,w) ∈ U ∧
      ∀ t ∈ U, ∃ v : H3ModQ, P1P1Same β.1 β.2 t.2 γ.1 γ.2 (v 0,v 1) ∧
        (t.1,v) ∈ ball (p,u) d := by
  let y := fun t : E × (ℂ × ℂ) =>
    (![p1FactorCoord β.1 γ.1 t.2.1,p1FactorCoord β.2 γ.2 t.2.2] : H3ModQ)
  obtain ⟨f,hf⟩ := cs_near (cs_eq e.1).1
  obtain ⟨g,hg⟩ := cs_near (cs_eq e.2).1
  have c₁ : Tendsto (fun t : E × (ℂ × ℂ) => t.2.1) (𝓝 (p,w)) (𝓝 w.1) :=
    continuous_snd.fst.tendsto _
  have c₂ : Tendsto (fun t : E × (ℂ × ℂ) => t.2.2) (𝓝 (p,w)) (𝓝 w.2) :=
    continuous_snd.snd.tendsto _
  have cy : Tendsto y (𝓝 (p,w)) (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · have af := f.tendsto.comp c₁
      rw [(cs_eq e.1).2] at af
      exact af
    refine Fin.cases ?_ (fun m => Fin.elim0 m) l
    have ag := g.tendsto.comp c₂
    rw [(cs_eq e.2).2] at ag
    exact ag
  have ct : Tendsto (fun t : E × (ℂ × ℂ) => (t.1,y t)) (𝓝 (p,w)) (𝓝 (p,u)) :=
    (continuous_fst.tendsto _).prodMk_nhds cy
  have hv : ∀ᶠ t : E × (ℂ × ℂ) in 𝓝 (p,w), ∃ v : H3ModQ,
      P1P1Same β.1 β.2 t.2 γ.1 γ.2 (v 0,v 1) ∧ (t.1,v) ∈ ball (p,u) d := by
    filter_upwards [c₁.eventually hf,c₂.eventually hg,ct.eventually (ball_mem_nhds _ hd)]
      with t et gt ht
    exact ⟨y t,⟨et,gt⟩,ht⟩
  obtain ⟨U,hU,ho,hp⟩ := _root_.mem_nhds_iff.mp hv
  exact ⟨U,ho,hp,fun _ h => hU h⟩

private lemma cs_core {E : Type} [NormedAddCommGroup E] (β γ : P1P1Chart)
    (K : Set (E × H3ModQ)) (hc : IsCompact K) :
    IsCompact {t : E × H3ModQ | t.2 ∈ closedBall 0 2 ∧ ∃ y : H3ModQ,
      (t.1,y) ∈ K ∧ P1P1Same β.1 β.2 (t.2 0,t.2 1) γ.1 γ.2 (y 0,y 1)} := by
  let T := {p : (E × H3ModQ) × H3ModQ |
    P1P1Same β.1 β.2 (p.2 0,p.2 1) γ.1 γ.2 (p.1.2 0,p.1.2 1)}
  have ht : IsClosed T :=
    (cs_closed β.1 γ.1 ((continuous_apply 0).comp continuous_snd)
      ((continuous_apply 0).comp continuous_fst.snd)).inter
    (cs_closed β.2 γ.2 ((continuous_apply 1).comp continuous_snd)
      ((continuous_apply 1).comp continuous_fst.snd))
  have h := ((hc.prod (isCompact_closedBall (0 : H3ModQ) 2)).inter_right ht).image
    (continuous_fst.fst.prodMk continuous_snd)
  convert h using 1
  ext u
  exact ⟨fun ⟨hu,y,hy,e⟩ => ⟨((u.1,y),u.2),⟨⟨hy,hu⟩,e⟩,rfl⟩,
    by rintro ⟨⟨⟨p,y⟩,v⟩,⟨⟨hy,hv⟩,e⟩,rfl⟩; exact ⟨hv,y,hy,e⟩⟩

private theorem cs_dense {E ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Set E) (X : ι → Set (E × H3ModQ)) (patch : ι → E → P1P1Chart)
    (hc : IsCompact S) (ho : ∀ i, IsOpen (X i))
    (hl : ∀ i p, ∀ u : H3ModQ, (p,u) ∈ X i → ∀ᶠ t in 𝓝 p, patch i t = patch i p)
    (hcov : ∀ p ∈ S, ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, (p,u) ∈ X i ∧
      P1P1Same β.1 β.2 w (patch i p).1 (patch i p).2 (u 0,u 1)) :
    ∃ (n : ℕ) (ref : Fin n → ι) (σ : Fin n → P1P1Chart) (K : Fin n → Set (E × H3ModQ)) (r : ℝ),
      0 < r ∧
      (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ X (ref i) ∧ patch (ref i) p.1 = σ i) ∧
      (∀ p ∈ S, ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ,
        P1P1Same β.1 β.2 w (σ i).1 (σ i).2 (u 0,u 1) ∧ closedBall (p,u) r ⊆ K i) := by
  classical
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let A := S ×ˢ closedBall (0 : ℂ × ℂ) 1
  have step (β : P1P1Chart) (t : A) :
      ∃ (i : ι) (z : H3ModQ) (d : ℝ) (U : Set (E × (ℂ × ℂ))),
        0 < d ∧ (∀ p ∈ closedBall (t.val.1,z) (2*d),
          p ∈ X i ∧ patch i p.1 = patch i t.val.1) ∧ IsOpen U ∧ t.val ∈ U ∧
        ∀ v ∈ U, ∃ y : H3ModQ,
          P1P1Same β.1 β.2 v.2 (patch i t.val.1).1 (patch i t.val.1).2 (y 0,y 1) ∧
          (v.1,y) ∈ ball (t.val.1,z) d := by
    obtain ⟨i,z,hz,e⟩ := hcov t.val.1 t.property.1 β t.val.2
    have hnear : ∀ᶠ v : E × H3ModQ in 𝓝 (t.val.1,z), v ∈ X i ∧ patch i v.1 = patch i t.val.1 :=
      ((ho i).eventually_mem hz).and ((continuous_fst.tendsto (t.val.1,z)).eventually (hl i _ _ hz))
    obtain ⟨r,hr,sub'⟩ := Metric.mem_nhds_iff.mp hnear
    let d := r/3
    have hd : 0 < d := by dsimp [d];linarith
    obtain ⟨U,o,m,y⟩ := cs_sub_ball t.val.1 z _ β t.val.2 e hd
    exact ⟨i,z,d,U,hd,fun v h => sub' (closedBall_subset_ball (by dsimp [d];linarith : 2*d < r) h),o,m,y⟩
  choose i z d U hd hK o m y using step
  have ca : IsCompact A := hc.prod (isCompact_closedBall _ _)
  choose F hF using fun β => ca.elim_finite_subcover (U β) (o β)
    (fun w hw => mem_iUnion.mpr ⟨⟨w,hw⟩,m β ⟨w,hw⟩⟩)
  let J := Σ β, ↥(F β)
  let tag := fun a : J => (a.2.val : A)
  let e := (Fintype.equivFin J).symm
  have hf : ∀ᶠ r : ℝ in 𝓝 0, ∀ b : J, r < d b.1 (tag b) :=
    eventually_all.mpr fun _ => Iio_mem_nhds (hd _ _)
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (pos.and
    (hf.filter_mono nhdsWithin_le_nhds)).exists
  let K := fun b : J => closedBall ((tag b).val.1,z b.1 (tag b)) (2*d b.1 (tag b))
  refine ⟨_,fun l => i (e l).1 (tag (e l)),fun l => patch (i (e l).1 (tag (e l))) (tag (e l)).val.1,
    fun l => K (e l),r,hr,fun l => ⟨isCompact_closedBall _ _,hK _ _⟩,?_⟩
  intro p hp β w
  obtain ⟨a,u,hu,ua⟩ := cs_ball β.1 w.1
  obtain ⟨b,v,hv,va⟩ := cs_ball β.2 w.2
  have hy : (u,v) ∈ closedBall (0 : ℂ × ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ua va
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp (hF (a,b) (show (p,(u,v)) ∈ A from ⟨hp,hy⟩))
  obtain ⟨w',⟨h1,h2⟩,h3⟩ := y (a,b) s (p,(u,v)) h
  let b₀ : J := ⟨(a,b),s,hs⟩
  obtain ⟨l,hl'⟩ := e.surjective b₀
  refine ⟨l,w',?_,?_⟩
  · dsimp only;rw [hl']; exact ⟨cs_comp hu h1,cs_comp hv h2⟩
  · dsimp only;rw [hl']
    intro x hx
    change x ∈ closedBall (s.val.1,z (a,b) s) (2*d (a,b) s)
    have lt : r < d (a,b) s := hr' b₀
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at h3
    exact (dist_triangle x (p,w') _).trans (by linarith)

set_option maxHeartbeats 1100000 in
theorem S_h_3_whole_sky_stars_v5_v1 : T_h_3_whole_sky_stars_v5 := by
  classical
  intro E ι _ _ _ S X patch hc ho hl hcov
  obtain ⟨n,j,σ,L,r,hr,hk,cov⟩ := cs_dense S X patch hc ho hl hcov
  refine ⟨n,j,σ,L,r,?_⟩
  intro same star
  refine ⟨hr,hk,cov,?_,?_⟩
  · intro m a β
    let D := fun b => {t : E × H3ModQ | t.2 ∈ closedBall 0 2 ∧
      ∃ y : H3ModQ, (t.1,y) ∈ L (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
    have hp (b) : IsCompact (D b) := cs_core β _ _ (hk (a b)).1
    have eq : star a β = D 0 ∩ ⋂ b, D b := by
      ext u
      rw [mem_inter_iff,mem_iInter]
      exact ⟨fun ⟨h,g⟩ => ⟨⟨h,g 0⟩,fun b => ⟨h,g b⟩⟩,
        fun ⟨h,g⟩ => ⟨h.1,fun b => (g b).2⟩⟩
    rw [eq]
    exact (hp 0).inter_right (isClosed_iInter fun b => (hp b).isClosed)
  · intro m a x β w hw
    obtain ⟨s,u,hu,hfu⟩ := cs_ball β.1 w.1
    obtain ⟨t,v,hv,hfv⟩ := cs_ball β.2 w.2
    let p : H3ModQ := ![u,v]
    have hp : p ∈ closedBall (0 : H3ModQ) 2 := by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      intro l
      refine le_trans ?_ (one_le_two : (1:ℝ) ≤ 2)
      refine Fin.cases hfu (fun l => ?_) l
      exact Fin.cases hfv (fun l => Fin.elim0 l) l
    refine ⟨(s,t),p,⟨hp,?_⟩,hu,hv⟩
    intro b
    obtain ⟨y,hy,h1,h2⟩ := hw b
    exact ⟨y,hy,cs_comp (cs_symm hu) h1,cs_comp (cs_symm hv) h2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
