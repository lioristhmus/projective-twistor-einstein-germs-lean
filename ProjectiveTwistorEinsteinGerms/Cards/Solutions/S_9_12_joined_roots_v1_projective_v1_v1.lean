module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_roots_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology
open scoped Matrix

-- A standard spin patch is open even at points missing from another patch.
private theorem openSpin (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((charts.1 _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((charts.1 _ _ _ _ _ _).mpr ht').symm⟩

private theorem unpack (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem openRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) (V : Set H3ModQ) (ho : IsOpen V) :
    IsOpen ((fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V) := by
  let f := fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have eq : (fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V =
      skySpinChart a b '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q 0,q 1),show (![q 0,q 1] : H3ModQ) ∈ V by rw [unpack]; exact hq,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
  rw [eq]
  exact openSpin charts conv a b _ (ho.preimage hf)

private lemma samePatch {a b : Bool} {q w : H3ModQ}
    (h : P1P1Same a b (q 0,q 1) a b (w 0,w 1)) : q = w := by
  have eq {a : Bool} {x y : ℂ} (h : P1Same a x a y) : x = y := by
    rcases h with ⟨_,rfl⟩ | ⟨hn,_⟩
    · rfl
    · exact (hn rfl).elim
  have h₀ : q 0 = w 0 := eq h.1
  have h₁ : q 1 = w 1 := eq h.2
  exact (unpack q).symm.trans (by rw [h₀,h₁,unpack])

private lemma liftModel (z : P9Pt) (h : CompactModelSky z) :
    (![0,0,z 2,0,z 4] : P9Pt) = z := by
  have hz : z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := h.1
  funext j
  fin_cases j
  · exact hz.1.symm
  · exact hz.2.1.symm
  · rfl
  · exact hz.2.2.symm
  · rfl

-- Intersect the requested neighborhoods only for the tuples active here.
private lemma reserveAll {X Tag : Type} [TopologicalSpace X] [Fintype Tag]
    (core : Tag → Set X) (x : X)
    (R : (n : Fin 5) → (Fin n.val → Tag) → Set X)
    (hr : ∀ (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x ∈ core (ts j)) → R n ts ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∀ (n : Fin 5) (ts : Fin n.val → Tag),
      (∀ j, x ∈ core (ts j)) → U ⊆ R n ts := by
  classical
  let P := fun (n : Fin 5) (ts : Fin n.val → Tag) =>
    if ∀ j, x ∈ core (ts j) then interior (R n ts) else univ
  let U := ⋂ n, ⋂ ts, P n ts
  have ho : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro n
    apply isOpen_iInter_of_finite
    intro ts
    unfold P
    split
    · exact isOpen_interior
    · exact isOpen_univ
  have hx : x ∈ U := by
    refine mem_iInter.mpr fun n => mem_iInter.mpr fun ts => ?_
    unfold P
    split
    · exact mem_interior_iff_mem_nhds.mpr (hr n ts (by assumption))
    · exact mem_univ _
  refine ⟨U,ho.mem_nhds hx,?_⟩
  intro n ts ht y hy
  have h : y ∈ P n ts := mem_iInter.mp (mem_iInter.mp hy n) ts
  rw [show P n ts = interior (R n ts) from ite_eq_left ht] at h
  exact interior_subset h

-- The compact tag supplies the same old angular reading as the chosen
-- hit chart. Open the old coordinates, then refine only once.
theorem S_9_12_joined_roots_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) : T_9_12_joined_roots_v1_projective_v1 := by
  classical
  intro k ι V E U C α β Tag _ _ _ _ _ _ _ _ a Tin Rrad D Λ O sites F
    B Q J X Sky Reading label L ctr r w hit angle Γ Δ Y S T V' W G H A K
    idx patch u model old e core ray edge hL good stars valid centerRead
  let σ := fun t => patch t (ctr t).1.1
  let base := fun t => {s : B | s ∈ Γ t ∧ (s,0) ∈ J.X (label t) ∧ patch t s = σ t}
  let ang := fun t => Y t ∩ J.V (label t)
  let chart := fun t (q : H3ModQ) => skySpinChart (σ t).1 (σ t).2 (q 0,q 1)
  let parent := fun t => base t ×ˢ (chart t '' ang t)
  have ob (t : Tag) : IsOpen (base t) := by
    have hc : Continuous (fun s : B => (s,(0 : MPt))) := continuous_id.prodMk continuous_const
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨hs,hx,he⟩
    have hh := hc.continuousAt (x := s)
    have hx' := hh.eventually ((J.open_base (label t)).mem_nhds hx)
    have hp := hh.eventually (F.modPatch_locally_constant (label t) (s,0) hx)
    filter_upwards [(good t).1.mem_nhds hs,hx',hp] with p h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃.trans he⟩
  have op (t : Tag) : IsOpen (parent t) :=
    (ob t).prod (openRead charts conv _ _ _ ((good t).2.1.inter (J.open_angle (label t))))
  have read (t : Tag) (s : B) (q : H3ModQ) (hs : s ∈ base t) (hq : q ∈ ang t) :
      valid t (old t s q) q := by
    obtain ⟨hΓ,hX,he⟩ := hs
    obtain ⟨hY,hV⟩ := hq
    obtain ⟨_,_,hΔ,hedge,hf,_⟩ := good t
    have hp := (hf s hΓ q hY 1 one_ne_zero).1
    refine ⟨rfl,hX,hV,he,hΓ,hY,hedge,hΔ hΓ,hp,?_,?_⟩
    · intro d hd
      have hc : ((q 0,q 1),d) ∈ h1SymbolCone (J.V (label t)) :=
        ⟨by rw [unpack]; exact hV,hd⟩
      obtain ⟨Z,_,_,hu,_,_,hm,hl⟩ := J.lift (label t) (s,0) hX
      exact ⟨hm hc,hu (hl _ hc).2,hf s hΓ q hY d hd⟩
    · intro R hr
      obtain ⟨hi,hx,hv,hst,hl,hrel,hbase,_⟩ := hr
      refine ⟨hi _,(hx _ _).mpr hX,(hv _).symm ▸ hV,hst _ _,hl _ _ _,hrel _ _ _,hbase _ _,?_⟩
      rw [hi]
      exact hp
  have same (t : Tag) (s : B) (q : H3ModQ) (hs : s ∈ base t) :
      old t s q = (s,chart t q) := by
    unfold old chart
    rw [hs.2.2]
  have lift (t : Tag) (x : X) (hx : x ∈ parent t) : ∃ q, valid t x q := by
    rcases x with ⟨s,z⟩
    rcases hx with ⟨hs,q,hq,hz⟩
    have he : old t s q = (s,z) := (same t s q hs).trans (congrArg (Prod.mk s) hz)
    exact ⟨q,he ▸ read t s q hs hq⟩
  have source (t : Tag) (x : X) (hx : x ∈ core t) : centerRead t x ∧ x ∈ parent t := by
    obtain ⟨⟨⟨s,z⟩,q⟩,hy,rfl⟩ := hx
    obtain ⟨hr,hget⟩ := hL t
    obtain ⟨hball,hz,hroot,hmatch⟩ := hget _ hy
    have hh := lt_of_le_of_lt (mem_closedBall.mp hball) hr
    rw [Prod.dist_eq,Prod.dist_eq] at hh
    obtain ⟨hs,hz'⟩ := max_lt_iff.mp (max_lt_iff.mp hh).1
    obtain ⟨hΓ,hY,hX,hV,he,ha⟩ := (good t).2.2.2.2.2 s hs z hz'
    have hm : model (u z) = z := liftModel z hz
    have hq : q = angle t (s,u z) := by
      have h := (ha (patch t s).1 (patch t s).2 (q 0,q 1)).mp (by rw [hm]; exact hmatch)
      rw [he] at h
      exact samePatch h
    have hb : s ∈ base t := ⟨hΓ,hX,he⟩
    have hv : q ∈ ang t := hq.symm ▸ (show angle t (s,u z) ∈ ang t from ⟨hY,hV⟩)
    refine ⟨⟨z,q,hy,hroot,hq.symm,read t s q hb hv⟩,?_⟩
    change old t s q ∈ parent t
    rw [same t s q hb]
    exact ⟨hb,q,hv,rfl⟩
  refine ⟨?_,fun t x hx => (source t x hx).1,parent,fun t =>
    ⟨op t,fun x hx => (source t x hx).2,lift t⟩,?_⟩
  · intro x t t' q q' ht ht'
    have hh := ht.1.trans ht'.1.symm
    exact ⟨hh,(charts.1 _ _ _ _ _ _).mp (congrArg Prod.snd hh)⟩
  intro reserve hr
  have all (x : ↥Sky) := reserveAll core x.val (reserve x) (hr x)
  choose U₀ hu hs using all
  obtain ⟨l,W₀,tag,pt,center,hcover,hw⟩ :=
    stars U₀ (fun _ => parent) (fun _ _ => univ) hu
      (fun x t ht => (op t).mem_nhds (source t x.val ht).2) (fun _ _ _ _ _ => univ_mem)
  refine ⟨l,W₀,tag,pt,center,hcover,?_⟩
  intro b
  obtain ⟨ho,hpt,hc,hsub,ha,hp,_,hn⟩ := hw b
  exact ⟨ho,hpt,hc,ha,hn,fun t ht => ⟨(source t _ ht).1,hp t ht⟩,
    fun n ts hts => hsub.trans (hs (center b) n ts hts)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
