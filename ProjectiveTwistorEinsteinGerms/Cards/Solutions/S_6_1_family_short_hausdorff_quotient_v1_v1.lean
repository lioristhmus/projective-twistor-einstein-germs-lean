module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_hausdorff_quotient_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_flow_classes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_cone_closed_test
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_flow_rep_limit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_sky_compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_1_family_short_hausdorff_quotient_v1` (Card 11, Block E-2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric WithLp Topology

private theorem fhq_hitBase_diff (c : Bool × Bool) : Differentiable ℂ (hitBase c) := by
  intro w
  rw [differentiableAt_pi]
  intro p
  have hl : ∀ i : Fin 5, DifferentiableAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => differentiableAt_pi.mp differentiableAt_id i
  show DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const 0
  · exact hl 0
  · exact hl 1
  · exact hl 2

private theorem fhq_nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => nullDir c (w 3, w 4)) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  have hl : ∀ i : Fin 5, Differentiable ℂ (fun w : Fin 5 → ℂ => w i) :=
    fun i w => differentiableAt_pi.mp differentiableAt_id i
  intro w
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 (w 3)).comp w (hl 3 w)).mul ((hs c.2 p.2 (w 4)).comp w (hl 4 w))

private theorem fhq_canonDir_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (fhq_hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (fhq_nullDir_diff c w) b
  exact h1.mul h2

private theorem fhq_base_of_two_reps {g : MetricField} {r : ℝ} {P : ShortDirection g r}
    {x k y v : Point} (h : shortRep P x k) (h' : shortRep P y v) : x = y := by
  obtain ⟨q, hq, hx, _⟩ := h
  obtain ⟨q', hq', hy, _⟩ := h'
  have hrel := Quotient.exact (hq.trans hq'.symm)
  exact hx.symm.trans (hrel.1.trans hy)

private theorem fhq_class_of_same_rep {g : MetricField} {r : ℝ} {P Q : ShortDirection g r}
    {x k : Point} (h : shortRep P x k) (h' : shortRep Q x k) : P = Q := by
  obtain ⟨q, hq, hx, hk⟩ := h
  obtain ⟨q', hq', hx', hk'⟩ := h'
  have he : q = q' := Subtype.ext (Prod.ext (hx.trans hx'.symm) (hk.trans hk'.symm))
  exact hq.symm.trans ((congrArg (Quotient.mk (shortLineSetoid g r)) he).trans hq')

theorem S_6_1_family_short_hausdorff_quotient_v1_v1
    (flowClasses : T_6_1_family_short_flow_classes_v1)
    (cone : T_4_2_short_cone_closed_test)
    (flowLim : T_4_2_short_flow_rep_limit)
    (sep : T_4_2_short_time_separation)
    (branches : T_4_2_sky_branch)
    (bounds : T_4_2_sky_branch_estimates)
    (est : T_4_2_hit_estimates)
    (slice : T_4_2_short_open_slice)
    (compact : T_4_2_short_sky_compact) :
    T_6_1_family_short_hausdorff_quotient_v1 := by
  classical
  intro ρ₀ R K T hR hRT hRρ
  dsimp only
  let d := T / 32
  let C := 4 * ρ₀ / d ^ 2
  let δ := min (min d R) ((1 / 72) / (C + 1))
  obtain ⟨hδ, hδR, hδT, hδ5, hδ5T, hFam⟩ := flowClasses ρ₀ R K T hR hRT hRρ
  have hT : 0 < T := by linarith
  intro g F γ hf r hr hrr
  obtain ⟨hChart, hClasses, hCore, hOpenHit⟩ := hFam g F γ hf
  let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
  have hClosed : IsClosed {b : ShortDirection g r × ShortDirection g r |
      shortFlowRelated g γ r R K T b.1 b.2} := by
    apply ((cone g r).2 _).mpr
    intro u q hrel hu
    let π := Quotient.mk (shortLineSetoid g r)
    let x := q.1.val.1
    let X := fun n => (u n).1.val.1
    have hx : ‖x‖ < r := ((pi_norm_le_iff_of_nonneg (norm_nonneg
      (toLp 2 x : EuclideanSpace ℂ Index))).2
        (fun i => PiLp.norm_apply_le (toLp 2 x : EuclideanSpace ℂ Index) i)).trans_lt q.1.property.1
    have hxn : Tendsto X atTop (𝓝 x) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hu
    choose Cseq Zseq Bseq hz hb hB using fun n => hCore r hr hrr (u n).1 (π (u n).2) (hrel n)
    let E := (Set.univ : Set (Bool × Bool)) ×ˢ
      (closedBall (0 : ℂ × ℂ) 1 ×ˢ closedBall (0 : ℂ × ℂ) (T / 2))
    have he : IsCompact E :=
      isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hm (n : ℕ) : (Cseq n, Zseq n, Bseq n) ∈ E :=
      ⟨Set.mem_univ _, mem_closedBall_zero_iff.mpr (hz n), mem_closedBall_zero_iff.mpr (hb n)⟩
    obtain ⟨⟨c, z, b⟩, ⟨_, hzz, hbb⟩, ψ, hψ, hh⟩ := he.tendsto_subseq hm
    have hc : Tendsto (fun n => Cseq (ψ n)) atTop (𝓝 c) := (continuous_fst.tendsto _).comp hh
    have heqc : ∀ᶠ n in atTop, Cseq (ψ n) = c :=
      hc ((isOpen_discrete ({c} : Set (Bool × Bool))).mem_nhds (Set.mem_singleton c))
    obtain ⟨ξ, hξ, hcξ⟩ := extraction_of_frequently_atTop heqc.frequently
    let j := ψ ∘ ξ
    have hj := hψ.tendsto_atTop.comp hξ.tendsto_atTop
    have hzlim : Tendsto (fun n => Zseq (j n)) atTop (𝓝 z) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp (hh.comp hξ.tendsto_atTop)
    have hblim : Tendsto (fun n => Bseq (j n)) atTop (𝓝 b) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp (hh.comp hξ.tendsto_atTop)
    obtain ⟨hz₁, hz₂⟩ := norm_prod_le_iff.mp (mem_closedBall_zero_iff.mp hzz)
    obtain ⟨hb₁, hb₂⟩ := norm_prod_le_iff.mp (mem_closedBall_zero_iff.mp hbb)
    let w := (skyBranch F γ T δ x c z).1
    let W := fun n => (skyBranch F γ T δ (X (j n)) c (Zseq (j n))).1
    have hxδ := hx.trans_le hrr
    have h3δ : 3 * δ ≤ T := by linarith
    obtain ⟨hB₁, hB₂⟩ := branches g F γ ρ₀ R K T δ T hf hδ hδR h3δ le_rfl
    have hhit := (hB₁ x c z hxδ (by linarith) (by linarith)).1
    have hmem : (x, z) ∈ {v : Point × (ℂ × ℂ) | ‖v.1‖ < δ / 5 ∧ ‖v.2.1‖ < 5 / 4 ∧ ‖v.2.2‖ < 5 / 4} :=
      ⟨hxδ, by linarith, by linarith⟩
    have hopen : IsOpen {v : Point × (ℂ × ℂ) | ‖v.1‖ < δ / 5 ∧ ‖v.2.1‖ < 5 / 4 ∧ ‖v.2.2‖ < 5 / 4} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
         (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    have hw : Tendsto W atTop (𝓝 w) := continuous_fst.continuousAt.tendsto.comp
      (((hB₂ c (x, z) hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt.tendsto.comp
        ((hxn.comp hj).prodMk_nhds hzlim))
    have hbound := (bounds g F γ ρ₀ R K T δ T hf hδ hδR h3δ le_rfl x c z hxδ
      (by linarith) (by linarith)).2.2.2 _ _ _ hhit
    have hbaseBound : ‖hitBase c w‖ ≤ 9 / 2 * ‖x‖ := hbound.2.1
    have hwδ : w ∈ canonChart δ c := ⟨by linarith, hhit.1.2⟩
    have hwr : w ∈ canonChart R c := ⟨hwδ.1.trans_le hδR, hwδ.2⟩
    let f := γ (hitBase c w) (canonDir F c w)
    have hF := hf.2.2.2.2.2.1
    have hbase := ((fhq_hitBase_diff c).continuous.tendsto w).comp hw
    have hdir := ((fhq_canonDir_diff g F R hF c w hwr.1).continuousAt.tendsto).comp hw
    obtain ⟨_, hnear, hK⟩ := (est g F γ ρ₀ R K T hf).1 c w hwr.1 hwr.2.1 hwr.2.2
    let p := (p1Hat c.1, p1Hat c.2)
    have hlarge : 1 / 100 < ‖canonDir F c w‖ := by
      have h := norm_sub_le (canonDir F c w p) (canonDir F c w p - 1)
      rw [sub_sub_cancel, norm_one] at h
      change ‖canonDir F c w p - 1‖ ≤ _ at hnear
      linarith [norm_le_pi_norm (canonDir F c w) p]
    have hrp (n : ℕ) := hB (j n)
    have hrn (n : ℕ) :
        let fn := γ (hitBase c (W n)) (canonDir F c (W n))
        shortRep (π (u (j n)).1) (fn (Bseq (j n)).1) (deriv fn (Bseq (j n)).1) ∧
        shortRep (π (u (j n)).2) (fn (Bseq (j n)).2) (deriv fn (Bseq (j n)).2) := by
      have hfixed : Cseq (j n) = c := hcξ n
      have h := hrp n
      dsimp only at h
      rw [hfixed] at h
      exact h
    have hπ : Continuous π := continuous_quotient_mk'
    have limit := flowLim g F γ ρ₀ R K T r hf
    have hP : shortRep (π q.1) (f b.1) (deriv f b.1) :=
      limit (_, _, b.1) (fun n => (hitBase c (W n), canonDir F c (W n), (Bseq (j n)).1))
        _ _ ⟨hwr.1, hK, by linarith⟩ hlarge
        (hbase.prodMk_nhds (hdir.prodMk_nhds ((continuous_fst.tendsto _).comp hblim)))
        ((hπ.comp continuous_fst).continuousAt.tendsto.comp (hu.comp hj)) (fun n => (hrn n).1)
    have hQ : shortRep (π q.2) (f b.2) (deriv f b.2) :=
      limit (_, _, b.2) (fun n => (hitBase c (W n), canonDir F c (W n), (Bseq (j n)).2))
        _ _ ⟨hwr.1, hK, by linarith⟩ hlarge
        (hbase.prodMk_nhds (hdir.prodMk_nhds ((continuous_snd.tendsto _).comp hblim)))
        ((hπ.comp continuous_snd).continuousAt.tendsto.comp (hu.comp hj)) (fun n => (hrn n).2)
    obtain ⟨θ, _, hinv, hcls⟩ := hChart c w hwδ
    have belong (P : ShortDirection g r) (t : ℂ) (ht : ‖t‖ ≤ T / 2)
        (rep : shortRep P (f t) (deriv f t)) : P ∈ shortGraphPlaque g r δ f θ := by
      have repCopy := rep
      obtain ⟨q', _, hx', _⟩ := repCopy
      have hball := q'.property.1
      rw [hx'] at hball
      have hcoord := (PiLp.norm_apply_le (toLp 2 (f t) : EuclideanSpace ℂ Index) p).trans_lt hball
      change ‖f t p‖ < r at hcoord
      have hfree : f t p ∈ ball 0 δ := mem_ball_zero_iff.mpr (by linarith)
      obtain ⟨htθ, hp⟩ := hinv (f t p) hfree
      have hd := (sep g F γ ρ₀ R K T hf c w hwr (θ (f t p)) t (by linarith) (by linarith)).1
      change ‖t - θ (f t p)‖ ≤ 2 * ‖f t p - f (θ (f t p)) p‖ at hd
      change f (θ (f t p)) p = f t p at hp
      rw [hp, sub_self, norm_zero, mul_zero] at hd
      have eq := sub_eq_zero.mp (norm_le_zero_iff.mp hd)
      refine ⟨f t p, hfree, ?_⟩
      rw [← eq]
      exact rep
    exact (hcls r hr hrr _ (belong _ _ hb₁ hP) _).mpr (belong _ _ hb₂ hQ)
  have hOpen : IsOpenQuotientMap (Quotient.mk L) := by
    let π := Quotient.mk (shortLineSetoid g r)
    let Q := Quotient.mk L
    have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
    have hQ : IsQuotientMap Q := isQuotientMap_quotient_mk'
    refine ⟨hQ.surjective, hQ.continuous, ?_⟩
    intro O ho
    apply hQ.isOpen_preimage.mp
    apply hπ.isOpen_preimage.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨P, hPO, hPq⟩ := hq
    have hrel : shortFlowRelated g γ r R K T (π q) P := Quotient.exact hPq.symm
    obtain ⟨c, W, hW, around⟩ := hOpenHit r hr hrr q
    let f := fun w => γ (hitBase c w) (canonDir F c w)
    let p := (p1Hat c.1, p1Hat c.2)
    have hcenter := around.self_of_nhds
    obtain ⟨hw, θ, hi, hclasses⟩ := hcenter
    obtain ⟨u, hu, hrep⟩ := (hclasses P).mp hrel
    let t := θ u
    have ht : ‖t‖ < T / 2 := (hi u hu).1
    have htT : ‖t‖ < T := by linarith
    have enlarge (w : Fin 5 → ℂ) (h : w ∈ canonChart δ c) : w ∈ canonChart R c :=
      ⟨h.1.trans_le hδR, h.2⟩
    have move := slice g F γ ρ₀ R K T r hf c (W q) t (enlarge _ hw) htT O P hPO ho hrep
    filter_upwards [around, hW.tendsto.eventually move] with v hv hz
    obtain ⟨hvw, θ', hinv, hcl⟩ := hv
    obtain ⟨P', hpO, hrep'⟩ := hz
    refine ⟨P', hpO, ?_⟩
    apply Eq.symm
    apply Quotient.sound
    apply (hcl P').mpr
    let u' := f (W v) t p
    have repCopy := hrep'
    obtain ⟨q', _, hx, _⟩ := repCopy
    have hball := q'.property.1
    rw [hx] at hball
    have hcoord := (PiLp.norm_apply_le (toLp 2 (f (W v) t) : EuclideanSpace ℂ Index) p).trans_lt hball
    change ‖u'‖ < r at hcoord
    have hu' : u' ∈ ball 0 δ := mem_ball_zero_iff.mpr (by linarith)
    obtain ⟨hθ, hin⟩ := hinv u' hu'
    have hsep := (sep g F γ ρ₀ R K T hf c (W v) (enlarge _ hvw) (θ' u') t (by linarith) htT).1
    change ‖t - θ' u'‖ ≤ 2 * ‖u' - f (W v) (θ' u') p‖ at hsep
    change f (W v) (θ' u') p = u' at hin
    rw [hin, sub_self, norm_zero, mul_zero] at hsep
    have he : t = θ' u' := sub_eq_zero.mp (norm_le_zero_iff.mp hsep)
    refine ⟨u', hu', ?_⟩
    rw [← he]
    exact hrep'
  have hT2 : T2Space (Quotient L) := by
    apply (t2Space_iff_of_isOpenQuotientMap hOpen).mpr
    convert hClosed using 1
    ext q
    change Quotient.mk L q.1 = Quotient.mk L q.2 ↔ shortFlowRelated g γ r R K T q.1 q.2
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := L) h⟩
  refine ⟨hClosed, hOpen, hT2, ?_⟩
  intro x hx
  let sky := {P : ShortDirection g r | ∃ k : Point, shortRep P x k}
  let : CompactSpace sky := isCompact_iff_compactSpace.mp (compact g r x hx)
  let : T2Space (Quotient L) := hT2
  have hc : Continuous (fun P : sky => Quotient.mk L P.val) :=
    continuous_quotient_mk'.comp continuous_subtype_val
  apply hc.isClosedEmbedding
  intro P Q he
  have hPQ : shortFlowRelated g γ r R K T P.val Q.val := Quotient.exact he
  obtain ⟨_, _, c, _, _, w, _, _, θ, _, _, _, _, _, _, hinv, cls⟩ := hClasses r hr hrr P.val
  let f := γ (hitBase c w) (canonDir F c w)
  let p := (p1Hat c.1, p1Hat c.2)
  obtain ⟨u, hu, hPu⟩ := (cls P.val).mp (Relation.EqvGen.refl _)
  obtain ⟨v, hv, hQv⟩ := (cls Q.val).mp hPQ
  obtain ⟨_, hPx⟩ := P.property
  obtain ⟨_, hQx⟩ := Q.property
  have hbase : f (θ u) = f (θ v) := (fhq_base_of_two_reps hPu hPx).trans (fhq_base_of_two_reps hQx hQv)
  have huv : u = v := (hinv u hu).2.symm.trans ((congrArg (fun y : Point => y p) hbase).trans (hinv v hv).2)
  subst v
  exact Subtype.ext (fhq_class_of_same_rep hPu hQv)

end ProjectiveTwistorEinsteinGerms.Cards
