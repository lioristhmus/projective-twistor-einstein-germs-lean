module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_disk_refinement_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_disk_joint_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix BigOperators

-- Across two different charts, the transition is the closed graph of
-- multiplication to one. This excludes the spurious inverse at zero.
private lemma closedFactor {X : Type} [TopologicalSpace X]
    (a b : Bool) {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | P1Same a (f x) b (g x)} := by
  by_cases h : a = b
  · simpa [P1Same,h] using (isClosed_eq hf hg)
  have he : {x | P1Same a (f x) b (g x)} = {x | f x * g x = 1} := by
    ext x
    change P1Same a (f x) b (g x) ↔ f x * g x = 1
    constructor
    · rintro (⟨e,_⟩ | ⟨_,hn,he⟩)
      · exact (h e).elim
      · rw [he, mul_inv_cancel₀ hn]
    · intro hx
      have hn : f x ≠ 0 := by
        intro e
        rw [e, zero_mul] at hx
        exact zero_ne_one hx
      refine Or.inr ⟨h,hn,?_⟩
      calc
        g x = ((f x)⁻¹ * f x) * g x := by rw [inv_mul_cancel₀ hn, one_mul]
        _ = (f x)⁻¹ := by rw [mul_assoc, hx, mul_one]
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private lemma compactAngles (i j : K5Chart) :
    let Q := {q : H3ModQ | ‖q 0‖ ≤ 1 ∧ ‖q 1‖ ≤ 1}
    IsCompact ((Q ×ˢ Q) ∩ {x : H3ModQ × H3ModQ |
      P1P1Same i.2 i.1 (x.1 0,x.1 1) j.2 j.1 (x.2 0,x.2 1)}) := by
  intro Q
  have hQ : Q = closedBall (0 : H3ModQ) 1 := by
    ext q
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    constructor
    · intro h n
      fin_cases n
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h 0,h 1⟩
  have hc : IsCompact Q := by
    rw [hQ]
    exact isCompact_closedBall _ _
  have h (a b : Bool) (n : Fin 2) :
      IsClosed {x : H3ModQ × H3ModQ | P1Same a (x.1 n) b (x.2 n)} :=
    closedFactor a b ((continuous_apply n).comp continuous_fst)
      ((continuous_apply n).comp continuous_snd)
  exact (hc.prod hc).inter_right ((h i.2 j.2 0).inter (h i.1 j.1 1))

-- Take the radii before selecting finitely many centres. The positive
-- margin is independent of the point subsequently tested for coverage.
private lemma bufferedCover {X : Type} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (U : K → Set X) (hU : ∀ x, U x ∈ 𝓝 x.val) :
    ∃ (s : Finset K) (d : ↥s → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ c : ↥s, 0 < d c ∧ closedBall c.val.val (d c + δ) ⊆ U c.val) ∧
      ∀ x ∈ K, ∃ c : ↥s, x ∈ closedBall c.val.val (d c) ∧ x ∈ U c.val := by
  classical
  choose ρ hρ sub using fun x => Metric.nhds_basis_closedBall.mem_iff.mp (hU x)
  obtain ⟨s,hs⟩ := hK.elim_nhds_subcover'
    (fun x hx => closedBall x (ρ ⟨x,hx⟩ / 2))
    (fun x hx => closedBall_mem_nhds x (half_pos (hρ ⟨x,hx⟩)))
  let d : ↥s → ℝ := fun c => ρ c.val / 2
  have hd (c : ↥s) : 0 < d c := half_pos (hρ c.val)
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c : ↥s, δ ≤ d c := by
    apply Filter.eventually_all.mpr
    intro c
    have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < d c := gt_mem_nhds (hd c)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hδ => hδ.le
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hsmall⟩ := (hpos.and hall).exists
  have big (c : ↥s) : closedBall c.val.val (d c + δ) ⊆ U c.val := by
    apply Set.Subset.trans _ (sub c.val)
    apply closedBall_subset_closedBall
    exact (add_le_add (le_refl (d c)) (hsmall c)).trans_eq (add_halves (ρ c.val))
  refine ⟨s,d,δ,hδ,fun c => ⟨hd c,big c⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hs hx)
  let c : ↥s := ⟨y,hy⟩
  exact ⟨c,h,big c (closedBall_subset_closedBall (le_add_of_nonneg_right hδ.le) h)⟩

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

-- Fibrewise equality on an open cone transfers all parts of the
-- definition, including analyticity of the new representative itself.
private lemma fibre_congr {V : Set H3ModQ} {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (he : opModEqOn (h1SymbolCone V) w v) :
    opModIsAnalytic d (h1SymbolCone V) w := by
  have h := hv.2
  rw [cone_eq] at h
  have eq (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      h3ModPiece (opModToH3Form d w) r p = h3ModPiece (opModToH3Form d v) r p :=
    he _ _ (conePt hp.1 hp.2)
  refine ⟨fun a ha p hp => (he a p hp).trans (hv.1 a ha p hp),?_⟩
  rw [cone_eq]
  refine ⟨h.1,h.2.1,h.2.2.1,fun r => ⟨?_,?_⟩,?_⟩
  · intro p hp
    exact ((h.2.2.2.1 r).1 p hp).congr
      (Filter.eventually_of_mem (h.1.mem_nhds hp) fun x hx => (eq r x hx).symm)
  · intro p hp c hc
    rw [eq r _ (h.2.1 p hp c hc),eq r _ hp]
    exact (h.2.2.2.1 r).2 p hp c hc
  · intro K hK hs
    obtain ⟨M,A,hM,hA,hf⟩ := h.2.2.2.2 K hK hs
    refine ⟨M,A,hM,hA,fun r p hp => ?_⟩
    change ‖h3ModPiece (opModToH3Form d w) r p‖ ≤ _
    rw [eq r p (hs hp)]
    exact hf r p hp

-- Equality on the full punctured cone preserves the compact estimates.
private lemma joint_congr {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (w μ) (v μ)) :
    h4JointModuleFamilyV1 Ω V d w := by
  have eq (μ : E) (hμ : μ ∈ Ω) (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      opModToH3Form d (w μ) r p.1 p.2 = opModToH3Form d (v μ) r p.1 p.2 :=
    he μ hμ _ ((p.1 0,p.1 1),p.2) ⟨by simpa only [vec_eta] using hp.1,hp.2⟩
  refine ⟨fun p hp => fibre_congr (hv.1 p hp) (he p hp),?_,?_⟩
  · intro r x hx
    refine (hv.2.1 r x hx).congr ?_
    filter_upwards [(hΩ.prod (show IsOpen (h3ConeDom V) from hV.prod isOpen_ne)).mem_nhds hx] with y hy
    exact (eq _ hy.1 r _ hy.2).symm
  · intro K W hK hk hW hsub
    obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2 K W hK hk hW hsub
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,?_⟩⟩
    intro r p hp
    change ‖opModToH3Form d (w μ) r p.1 p.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [eq μ (hk hμ) r p (hsub hp)]
    exact (hf μ hμ).2.2 r p hp

private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

end

-- The chosen operators are fixed before any jet or output representative
-- is tested. Equality on the entire open restriction is essential here.
private lemma inverseJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (jet : T_h_5_finite_analytic_jets_v1) {Δ : Set E} {X Y : Set H3ModQ}
    (F G : E → OpModSec → OpModSec) (ou : IsOpen Δ) (ox : IsOpen X) (oy : IsOpen Y)
    (fwd : ∀ d v, h4JointModuleFamilyV1 Δ X d v →
      h4JointModuleFamilyV1 Δ Y d (fun μ => F μ (v μ)))
    (rev : ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
      h4JointModuleFamilyV1 Δ X d (fun μ => G μ (w μ)))
    (both : ∀ μ ∈ Δ,
      (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
        opModEqOn (h1SymbolCone X) (G μ (F μ v)) v) ∧
      ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
        opModEqOn (h1SymbolCone Y) (F μ (G μ w)) w) :
    let jets := fun (Δ : Set E) (V : Set H3ModQ) (v w : E → OpModSec) =>
      ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom V →
        h5JetEq n p (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
    (∀ d v, h4JointModuleFamilyV1 Δ X d v →
      jets Δ X (fun μ => G μ (F μ (v μ))) v ∧
      ∀ w : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Y) (w μ) (F μ (v μ))) →
        h4JointModuleFamilyV1 Δ Y d w ∧ jets Δ Y w (fun μ => F μ (v μ))) ∧
    (∀ d w, h4JointModuleFamilyV1 Δ Y d w →
      jets Δ Y (fun μ => F μ (G μ (w μ))) w ∧
      ∀ v : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone X) (v μ) (G μ (w μ))) →
        h4JointModuleFamilyV1 Δ X d v ∧ jets Δ X v (fun μ => G μ (w μ))) := by
  intro jets
  constructor
  · intro d v hv
    have fv := fwd d v hv
    refine ⟨eqJets jet ou ox (rev d _ fv) (fun p h => (both p h).1 d _ (hv.1 p h)),?_⟩
    intro v' eq
    have hv' := joint_congr ou oy fv eq
    exact ⟨hv',eqJets jet ou oy hv' eq⟩
  · intro d v hv
    have gv := rev d v hv
    refine ⟨eqJets jet ou oy (fwd d _ gv) (fun p h => (both p h).2 d _ (hv.1 p h)),?_⟩
    intro v' eq
    have hv' := joint_congr ou ox gv eq
    exact ⟨hv',eqJets jet ou ox hv' eq⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
/-- Keep the actual edge and its two standardizations at each centre.
First add the jet restrictions of those same intertwiners. Then pass
to a finite subcover and restrict the choices by its inclusion, so
the coverage tests cannot select new comparisons. -/
theorem S_9_12_generated_disk_refinement_v1_projective_v1_v1
    (joint : T_9_12_generated_disk_joint_v1_projective_v1)
    (jet : T_h_5_finite_analytic_jets_v1) :
    T_9_12_generated_disk_refinement_v1_projective_v1 := by
  classical
  intro P src k a ha u v pick B D Ω E M U b Z A pt J L ψ ξ point C f op chart jets
  have orig := joint src a ha u v
  refine ⟨orig.1,orig.2.1,orig.2.2.1,?_⟩
  intro r hr hRe
  have inside : a.retained ×ˢ closedBall (0 : ℂ) r ⊆ M := by
    rintro ⟨p,ε⟩ ⟨hp,hε⟩
    have h0 : (p,(0 : ℂ)) ∈ M :=
      orig.2.1 ⟨hp,mem_closedBall_self zero_le_one⟩
    exact ⟨h0.1,closedBall_subset_ball hRe hε⟩
  refine ⟨inside,?_⟩
  intro i j σ τ χ η R α lam β comparison selected Q angles K
  have compact : IsCompact K :=
    (ha.2.1.prod (isCompact_closedBall (0 : ℂ) r)).prod (compactAngles i j)
  have readAt (x : H3ModQ × H3ModQ) (hx : x ∈ angles) :=
    orig.2.2.2 i j x.1 x.2 hx.1.1.1 hx.1.1.2 hx.1.2.1 hx.1.2.2 hx.2
  have matchAt (x : H3ModQ × H3ModQ) (hx : x ∈ angles) :
      χ x.1 = x.2 ∧ η x.2 = x.1 :=
    ⟨(readAt x hx).1,(readAt x hx).2.1⟩
  refine ⟨compact,compact.image (continuous_fst.prodMk continuous_snd.fst),matchAt,?_⟩
  have atCentre (x : K) :
      ∃ (Δ : Set E) (Y X : Set H3ModQ) (z t : ℝ) (F G : E → OpModSec → OpModSec),
        selected x.val.1 x.val.2.1 Δ Y X z t F G := by
    obtain ⟨Δ,Y,X,z,t,F,G,h⟩ :=
      (readAt x.val.2 x.property.2).2.2 x.val.1 (inside x.property.1)
    refine ⟨Δ,Y,X,z,t,F,G,h,?_⟩
    intro Λ S T oΛ sub oS sX oT tY fwd rev
    have regular := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have move := regular.1 Λ S T oΛ sub oS sX oT tY
    exact inverseJets jet F G oΛ oS oT (move.1 fwd) (move.2 rev)
      (fun μ hμ => regular.2.1 μ (sub hμ) S T oS sX oT tY fwd rev)
  choose Δ Y X z t F G data using atCentre
  let window := fun x : K => Δ x ×ˢ (Y x ×ˢ X x)
  have nhd (x : K) : window x ∈ 𝓝 x.val := by
    have h := (data x).1
    have y := h.2.2.2
    have w := y.2.2.2
    have hx : x.val.2.2 ∈ X x := (matchAt _ x.property.2).1 ▸ w.2.2.1
    exact (h.1.prod (y.1.prod w.1)).mem_nhds ⟨h.2.1,y.2.2.1,hx⟩
  obtain ⟨s,d,δ,hδ,buf,covers⟩ := bufferedCover compact window nhd
  refine ⟨s,d,δ,fun c => Δ c.val,fun c => Y c.val,fun c => X c.val,
    fun c => z c.val,fun c => t c.val,fun c => F c.val,fun c => G c.val,
    hδ,fun c => ⟨(buf c).1,(buf c).2,data c.val⟩,covers,?_,?_⟩
  · rintro p hp ε hε q hq ⟨q',hq',hs⟩
    have inDisk : ε ∈ closedBall (0 : ℂ) r := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hang : (q,q') ∈ angles := ⟨⟨hq,hq'⟩,hs⟩
    obtain ⟨c,_,hw⟩ := covers ((p,ε),(q,q')) ⟨⟨hp,inDisk⟩,hang⟩
    have e : χ q = q' := (matchAt _ hang).1
    exact ⟨c,hw.1,hw.2.1,e.symm ▸ hw.2.2⟩
  · intro p hp x hx
    have one : (1 : ℂ) ∈ closedBall (0 : ℂ) r := by
      rwa [Metric.mem_closedBall, dist_zero_right, norm_one]
    exact covers ((p,(1 : ℂ)),x) ⟨⟨hp,one⟩,hx⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
