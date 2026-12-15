module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_common_spin_buffer_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace Filter Metric Set
open scoped Topology

private abbrev Z := ℂ × ℂ

-- The inversion graph stays closed across the two missing poles.
private theorem closedSpinGraph {Z : Type} [TopologicalSpace Z] (a b : Bool)
    {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z | P1Same a (f z) b (g z)} := by
  by_cases h : a = b
  · simpa [P1Same,h] using isClosed_eq hf hg
  have he : {z | P1Same a (f z) b (g z)} = {z | f z * g z = 1} := by
    ext z
    constructor
    · rintro (⟨h',_⟩ | ⟨_,hn,he⟩)
      · exact (h h').elim
      · change f z * g z = 1
        rw [he,mul_inv_cancel₀ hn]
    · intro he
      change f z * g z = 1 at he
      have hn : f z ≠ 0 := fun hz => zero_ne_one (by simpa only [hz,zero_mul] using he)
      refine Or.inr ⟨h,hn,?_⟩
      calc
        g z = (f z)⁻¹ * (f z * g z) := (inv_mul_cancel_left₀ hn _).symm
        _ = (f z)⁻¹ := by rw [he,mul_one]
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private theorem direction {a b : Bool} {u v : ℂ} (h : P1Same a u b v) :
    ∃ e : ℂ → ℂ, e u = v ∧ ContinuousAt e u ∧ ∀ᶠ x in 𝓝 u, P1Same a x b (e x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,hz,rfl⟩
  · exact ⟨id,rfl,continuousAt_id,Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨Inv.inv,rfl,continuousAt_id.inv₀ hz,
      (eventually_ne_nhds hz).mono fun _ k => Or.inr ⟨hne,k,rfl⟩⟩

private theorem topSky (charts : T_4_2_sky_open_presentation) :
    T2Space SkySpinPoint ∧ ∀ a b, IsOpenMap (skySpinChart a b) := by
  obtain ⟨ident,_,onto,_⟩ := charts
  have op (a b : Bool) : IsOpenMap (skySpinChart a b) := by
    intro U hU c d
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨w,hw,he⟩
    have e := (ident _ _ _ _ _ _).mp he.symm
    obtain ⟨f,ef,cf,nf⟩ := direction e.1
    obtain ⟨g,eg,cg,ng⟩ := direction e.2
    have C : ContinuousAt (fun u : Z => (f u.1,g u.2)) z :=
      (cf.comp continuousAt_fst).prodMk (cg.comp continuousAt_snd)
    have m : (f z.1,g z.2) ∈ U := by rw [ef,eg]; exact hw
    filter_upwards [C.eventually (hU.mem_nhds m),continuousAt_fst.tendsto.eventually nf,
      continuousAt_snd.tendsto.eventually ng] with t ht x y
    exact ⟨_,ht,((ident _ _ _ _ _ _).mpr ⟨x,y⟩).symm⟩
  refine ⟨?_,op⟩
  · constructor
    intro x y hne
    obtain ⟨a,b,z,rfl⟩ := onto x
    obtain ⟨c,d,w,rfl⟩ := onto y
    let E : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {v | P1P1Same a b v.1 c d v.2}
    have hE : IsClosed E :=
      (closedSpinGraph a c continuous_fst.fst continuous_snd.fst).inter
        (closedSpinGraph b d continuous_fst.snd continuous_snd.snd)
    have hn : (z,w) ∈ Eᶜ := fun h => hne ((ident _ _ _ _ _ _).mpr h)
    obtain ⟨U,V,hu,hz,hv,hw,hsub⟩ := mem_nhds_prod_iff'.mp (hE.isOpen_compl.mem_nhds hn)
    refine ⟨_,_,op a b U hu,op c d V hv,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu',rfl⟩ ⟨v,hv',he⟩
    exact hsub (show (u,v) ∈ U ×ˢ V from ⟨hu',hv'⟩) ((ident _ _ _ _ _ _).mp he.symm)

private theorem shrink {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (op : ∀ a b, IsOpenMap (skySpinChart a b)) (charts : T_4_2_sky_open_presentation)
    (L : Set SkySpinPoint) (cp : IsCompact L)
    (G : P → SkySpinPoint → E) (D : P → SkySpinPoint → Prop)
    (ok : ∀ a b z, skySpinChart a b z ∈ L →
      (∃ m : (P × Z) →L[ℂ] E, HasStrictFDerivAt
        (fun t : P × Z => G t.1 (skySpinChart a b t.2)) m (0,z)) ∧
      ∀ᶠ t : P × Z in 𝓝 (0,z), D t.1 (skySpinChart a b t.2)) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 (0 : P), ∀ x ∈ L, D t x ∧ ‖G t x - G 0 x‖ ≤ M * ‖t‖ := by
  let B (m : ℝ) := {q : P × SkySpinPoint | D q.1 q.2 ∧ ‖G q.1 q.2 - G 0 q.2‖ ≤ m * ‖q.1‖}
  let R (m : ℝ) := (fun x => ((0 : P),x)) ⁻¹' interior (B m)
  have opens (m : ℝ) : IsOpen (R m) :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have mono : Monotone R := by
    intro m n h
    apply preimage_mono
    apply interior_mono
    exact fun _ hq => ⟨hq.1,hq.2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
  have cov : L ⊆ ⋃ m, R m := by
    intro x hx
    obtain ⟨a,b,z,rfl⟩ := charts.2.2.1 x
    obtain ⟨⟨l,h⟩,ev⟩ := ok a b z hx
    obtain ⟨K,S,hS,hK⟩ := h.exists_lipschitzOnWith
    have near : ∀ᶠ t : P × Z in 𝓝 (0,z), (t.1,skySpinChart a b t.2) ∈ B K := by
      have oth : Tendsto (fun q : P × Z => ((0 : P),q.2)) (𝓝 ((0 : P),z)) (𝓝 (0,z)) :=
        (continuousAt_const.prodMk continuousAt_snd).tendsto
      filter_upwards [hS, oth hS,ev] with t h₁ h₂ hd
      refine ⟨hd,?_⟩
      have e : dist t ((0 : P),t.2) = ‖t.1‖ := by
        simp only [Prod.dist_eq,dist_self,dist_zero_right,max_eq_left (norm_nonneg _)]
      have w := hK.dist_le_mul t h₁ (0,t.2) h₂
      rw [e,dist_eq_norm] at w
      exact w
    have oi : IsOpenMap (id : P → P) := fun _ h' => by simpa using h'
    have g := (oi.prodMap (op a b)).image_mem_nhds
      (x := ((0 : P),z)) (s := {t | (t.1,skySpinChart a b t.2) ∈ B K}) near
    refine mem_iUnion.mpr ⟨K,mem_interior_iff_mem_nhds.mpr (mem_of_superset g ?_)⟩
    rintro _ ⟨t,ht,rfl⟩
    exact ht
  obtain ⟨m,hm⟩ := cp.elim_directed_cover R opens cov mono.directed_le
  have tube : ({0} : Set P) ×ˢ L ⊆ interior (B m) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := mem_singleton_iff.mp ht
    exact hm hx
  obtain ⟨A,E',o,_,cover,covered,region⟩ :=
    generalized_tube_lemma isCompact_singleton cp isOpen_interior tube
  refine ⟨m,?_⟩
  filter_upwards [o.mem_nhds (cover (mem_singleton 0))] with t ht
  intro x hx
  exact (show (t,x) ∈ B m from interior_subset (region (show (t,x) ∈ A ×ˢ E' from ⟨ht,covered hx⟩)))

theorem S_4_2_common_spin_buffer_v4_v1 (charts : T_4_2_sky_open_presentation)
    (compact : T_4_2_spin_sky_compact_homeomorph) :
    T_4_2_common_spin_buffer_v4 := by
  classical
  intro P E ι _ _ _ _ V cov G D ok
  obtain ⟨haus,op⟩ := topSky charts
  let : T2Space SkySpinPoint := haus
  let : CompactSpace SkySpinPoint := ⟨compact.1⟩
  have small (x : SkySpinPoint) : ∃ i K, IsCompact K ∧ x ∈ interior K ∧
      K ⊆ (V i : Set SkySpinPoint) := by
    obtain ⟨i,m⟩ := cov x
    obtain ⟨L,hL,hx,sub⟩ := exists_compact_between isCompact_singleton
      (V i).isOpen (singleton_subset_iff.mpr m)
    exact ⟨i,L,hL,hx (mem_singleton _),sub⟩
  choose A K cp inside sub using small
  obtain ⟨F,cover⟩ := compact.1.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun y _ => mem_iUnion.mpr ⟨y,inside y⟩)
  let W : ↥F → Opens SkySpinPoint := fun i => ⟨interior (K i.val),isOpen_interior⟩
  have pair (p : ↥F × ↥F) := shrink op charts (K p.1.val ∩ K p.2.val)
    ((cp p.1.val).inter_right (cp p.2.val).isClosed)
    (G (A p.1.val) (A p.2.val)) (D (A p.1.val) (A p.2.val))
    (fun a b z hz => ok _ _ a b z (sub _ hz.1) (sub _ hz.2))
  choose B hB using pair
  obtain ⟨M,hM⟩ := (finite_range B).bddAbove
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hB)
  refine ⟨↥F, inferInstance, fun i => A i.val,W,r,max M 0,hr,le_max_right _ _,
    fun i _ hx => sub _ (interior_subset hx),?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := mem_iUnion.mp (cover (mem_univ x))
    obtain ⟨hy,hxy⟩ := mem_iUnion.mp h
    exact ⟨⟨y,hy⟩,hxy⟩
  · intro t ht i j x hi hj
    obtain ⟨hd,hm⟩ := h ht (i,j) x ⟨interior_subset hi,interior_subset hj⟩
    exact ⟨hd,hm.trans (mul_le_mul_of_nonneg_right
      (le_trans (hM (mem_range_self (i,j))) (le_max_left _ _)) (norm_nonneg _))⟩

end ProjectiveTwistorEinsteinGerms.Cards
