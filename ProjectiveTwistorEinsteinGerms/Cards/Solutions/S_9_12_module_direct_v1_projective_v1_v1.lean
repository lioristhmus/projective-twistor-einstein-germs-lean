module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_module_direct_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private abbrev Dom := Set ((ℂ × ℂ) × ℂ)
private abbrev Arrow := OpModSec → OpModSec
private def carries (X Y : Dom) (f : Arrow) : Prop :=
  (∀ j p, opModIsAnalytic j X p → opModIsAnalytic j Y (f p)) ∧
  (∀ j p q, opModIsAnalytic j X p → opModIsAnalytic j X q → opModEqOn X p q →
    opModEqOn Y (f p) (f q))

private def cancels (X : Dom) (g f : Arrow) : Prop :=
  ∀ j p, opModIsAnalytic j X p → opModEqOn X (g (f p)) p

private theorem compose {X Y Z : Dom} {f g : Arrow}
    (gf : carries Y Z g) (ff : carries X Y f) : carries X Z (g ∘ f) :=
  ⟨fun j p hp => gf.1 j _ (ff.1 j p hp),
   fun j p q hp hq eq =>
     gf.2 j _ _ (ff.1 j p hp) (ff.1 j q hq) (ff.2 j p q hp hq eq)⟩

private theorem chain {X : Dom} {p q r : OpModSec}
    (a : opModEqOn X p q) (b : opModEqOn X q r) : opModEqOn X p r :=
  fun k x hx => (a k x hx).trans (b k x hx)

private theorem reverseEq {X : Dom} {p q : OpModSec}
    (a : opModEqOn X p q) : opModEqOn X q p :=
  fun k x hx => (a k x hx).symm

-- Compare the exact H.1 domain with the punctured cone, including all scales.
private theorem oldChart {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
    {p₀ : ℂ × ℂ} {V X : Set H3ModQ} {z t : ℝ}
    {phase : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {e eInv : Arrow}
    (hO : OpIsLocallyStandardModuleAtV2 O 0)
    (hc : H1ChosenStraighteningV1 O 0 i p₀ V z t phase straight e eInv)
    (ho : IsOpen X) (hs : X ⊆ V) :
    let S := h1SymbolCone X
    carries S S e ∧ carries S S eInv ∧ cancels S eInv e ∧ cancels S e eInv := by
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 X ho hs
  have hw : {p ∈ O.modDom 0 i | (![p.1.1,p.1.2] : H3ModQ) ∈ X} = h1SymbolCone X := by
    ext p
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hO.1 i).2 p hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![p.1.1,p.1.2] (hs hv) p.2 hn,hv⟩
  rw [hw] at hl
  have ha := hl.2.2.2.1
  have hi := hl.2.2.2.2.1
  exact ⟨⟨fun j p hp => (ha j p hp).1,fun j p q hp hq eq => (hl.1 j p q hp hq eq).1⟩,
    ⟨fun j p hp => (ha j p hp).2,fun j p q hp hq eq => (hl.1 j p q hp hq eq).2⟩,
    fun j p hp => (hi j p hp).1,fun j p hp => (hi j p hp).2⟩

private theorem localChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {T S X : Set H3ModQ} {χ : E → H3ModQ → H3ModQ}
    {B C : E → Arrow} {p : E}
    (h : h912JoinedChartV1 Ω T S χ B C) (hp : p ∈ Ω) (ox : IsOpen X) (sx : X ⊆ S) :
    let Y := h912JoinedDomainV1 T χ X p
    IsOpen Y ∧ χ p '' Y = X ∧
    h912JoinedMapV1 Y X (B p) ∧ h912JoinedMapV1 X Y (C p) ∧
    h912JoinedInverseV1 X (B p) (C p) ∧ h912JoinedInverseV1 Y (C p) (B p) := by
  intro Y
  have cp : ContinuousOn (χ p) T :=
    h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hp,hx⟩)
  have oy : IsOpen Y := cp.isOpen_inter_preimage h.target ox
  have eq : χ p '' Y = X := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      exact hq.2
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := h.covers p hp (sx hx)
      exact ⟨q,⟨hq,hx⟩,rfl⟩
  exact ⟨oy,eq,h.fibre p hp X Y ox sx oy inter_subset_left eq⟩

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

private theorem jsRestrict {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Y) v) :
    opModIsAnalytic d (h1SymbolCone X) v := by
  have h := hv.2
  rw [cone_eq] at h
  have hm : h3ConeDom X ⊆ h3ConeDom Y := fun _ hx => ⟨hs hx.1,hx.2⟩
  refine ⟨fun k hk p hp => hv.1 k hk p ⟨hs hp.1,hp.2⟩,?_⟩
  rw [cone_eq]
  exact ⟨ho.prod isOpen_ne, fun _ hp _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(h.2.2.2.1 r).1.mono hm,fun p hp => (h.2.2.2.1 r).2 p (hm hp)⟩,
    fun K hk hK => h.2.2.2.2 K hk (hK.trans hm)⟩

private theorem jsJointRestrict {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {Δ : Set E} {d : ℤ} {v : E → OpModSec} (hv : h4JointModuleFamilyV1 Δ Y d v) :
    h4JointModuleFamilyV1 Δ X d v := by
  have hm : h3ConeDom X ⊆ h3ConeDom Y := fun _ hx => ⟨hs hx.1,hx.2⟩
  exact ⟨fun p hp => jsRestrict ho hs (hv.1 p hp),
    fun r x hx => hv.2.1 r x ⟨hx.1,hm hx.2⟩,
    fun K W hk sk hw sw => hv.2.2 K W hk sk hw (sw.trans hm)⟩

private theorem jsEq (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z) (hv : h4JointModuleFamilyV1 Δ Z d v)
    (h : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    h912JoinedEquationV1 Δ Z d v w :=
  ⟨h,hv,joint_congr hΔ hZ hv (fun p hp a x hx => (h p hp a x hx).symm),eqJets jets hΔ hZ hv h⟩

-- Isomorphisms are composed only on cones where both maps preserve
-- analyticity and equality of sections.
private theorem cancelComp {X Y Z : Dom} {a b c d : Arrow}
    (ha : carries X Y a) (hb : carries Y X b) (hc : carries Y Z c) (hd : carries Z Y d)
    (hba : cancels X b a) (hdc : cancels Y d c) : cancels X (b ∘ d) (c ∘ a) := by
  intro j v hv
  have av := ha.1 j v hv
  exact chain (hb.2 j _ _ (hd.1 j _ (hc.1 j _ av)) av (hdc j _ av)) (hba j v hv)

private theorem inverseProducts {Δ : Set E} {Z St Ss U : Set H3ModQ}
    {Ω : Set E} {χ : E → H3ModQ → H3ModQ} {f g : E → Arrow}
    (chart : h912JoinedChartV1 Ω St Ss χ f g)
    (od : IsOpen Δ) (sd : Δ ⊆ Ω) (oz : IsOpen Z) (sz : Z ⊆ St)
    (ou : IsOpen U) (su : U ⊆ Ss) (image : ∀ p ∈ Δ, MapsTo (χ p) Z U)
    (lift : E → H3ModQ → H3ModQ)
    (select : ∀ p ∈ Δ, ∀ q ∈ χ p '' Z, lift p q ∈ Z ∧ χ p (lift p q) = q)
    (η : E → H3ModQ → H3ModQ)
    (cont : ContinuousOn (fun x : E × H3ModQ => η x.1 x.2) (Δ ×ˢ U))
    (inv : ∀ p ∈ Δ, LeftInvOn (η p) (χ p) St)
    (p : E) (hp : p ∈ Δ) (w : H3ModQ) (hw : w ∈ Z) :
    lift p (χ p w) = w ∧
    ∃ D X, IsOpen D ∧ p ∈ D ∧ D ⊆ Δ ∧ IsOpen X ∧ χ p w ∈ X ∧ X ⊆ U ∧
      ∀ s ∈ D, X ⊆ χ s '' Z := by
  obtain ⟨hit,eq⟩ := select p hp _ (mem_image_of_mem (χ p) hw)
  constructor
  · exact (inv p hp (sz hit)).symm.trans ((congrArg (η p) eq).trans (inv p hp (sz hw)))
  let q := χ p w
  let A := (Δ ×ˢ U) ∩ (fun x : E × H3ModQ => η x.1 x.2) ⁻¹' Z
  have o : IsOpen A := cont.isOpen_inter_preimage (od.prod ou) oz
  have mem : (p,q) ∈ A := ⟨⟨hp,image p hp hw⟩,show η p q ∈ Z from (inv p hp (sz hw)).symm ▸ hw⟩
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds mem)
  have hitA (s : E) (hs : s ∈ Metric.ball p δ) (r : H3ModQ) (hr : r ∈ Metric.ball q δ) :
      (s,r) ∈ A := sub (show (s,r) ∈ Metric.ball (p,q) δ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hs,Metric.mem_ball.mp hr⟩)
  refine ⟨Metric.ball p δ,Metric.ball q δ,Metric.isOpen_ball,Metric.mem_ball_self pos,
    fun _ hs => (hitA _ hs q (Metric.mem_ball_self pos)).1.1,Metric.isOpen_ball,
    Metric.mem_ball_self pos,fun _ hr => (hitA p (Metric.mem_ball_self pos) _ hr).1.2,?_⟩
  intro s hs r hr
  have ok := hitA s hs r hr
  obtain ⟨y,hy,rfl⟩ := chart.covers s (sd ok.1.1) (su ok.1.2)
  have m : η s (χ s y) ∈ Z := ok.2
  exact ⟨y,(inv s ok.1.1 hy) ▸ m,rfl⟩

-- A pair of representatives is chosen once per actual reading, at all
-- orders and all heights. Backward coefficients use a lift of the old
-- angle into the very same product, never a second family of comparisons.
set_option maxHeartbeats 1600000 in
private theorem glue (jets : T_h_5_finite_analytic_jets_v1)
    {Ω Δ' : Set E} {Z' St Ss U₀ : Set H3ModQ}
    {χ : E → H3ModQ → H3ModQ} {f g e eInv : E → Arrow}
    (chart : h912JoinedChartV1 Ω St Ss χ f g)
    (od : IsOpen Δ') (sd : Δ' ⊆ Ω) (oz : IsOpen Z') (sz : Z' ⊆ St)
    (ou : IsOpen U₀) (su : U₀ ⊆ Ss) (img : ∀ p ∈ Δ', MapsTo (χ p) Z' U₀)
    (old : ∀ p ∈ Δ', ∀ X, IsOpen X → X ⊆ U₀ →
      let S := h1SymbolCone X
      carries S S (e p) ∧ carries S S (eInv p) ∧
      cancels S (eInv p) (e p) ∧ cancels S (e p) (eInv p))
    (record : ↥(Δ' ×ˢ Z') → Arrow × Arrow → Prop) :
    let P := E
    let Pt := ↥(Δ' ×ˢ Z')
    let direct := fun p => f p ∘ e p
    let inverse := fun p => eInv p ∘ g p
    let Y₀ := h912JoinedDomainV1 St χ U₀
    (∀ x : Pt, ∃ a, record x a ∧
      let p := x.val.1
      let w := x.val.2
      ∃ X Y, IsOpen X ∧ χ p w ∈ X ∧ IsOpen Y ∧ w ∈ Y ∧
        (∀ j h, opModIsAnalytic j (h1SymbolCone U₀) h →
          opModEqOn (h1SymbolCone Y) (a.1 h) (direct p h)) ∧
        ∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
          opModEqOn (h1SymbolCone X) (a.2 h) (inverse p h)) →
    ∃ (pair : P → H3ModQ → (OpModSec → OpModSec) × (OpModSec → OpModSec))
      (lift : P → H3ModQ → H3ModQ),
      let read := fun p h (j : ℤ) (x : ℂ × ℂ) (t : ℂ) =>
        (pair p ![x.1,x.2]).1 h j x t
      let back := fun p h (j : ℤ) (x : ℂ × ℂ) (t : ℂ) =>
        (pair p (lift p ![x.1,x.2])).2 h j x t
      (∀ x : Pt, record x (pair x.val.1 x.val.2)) ∧
      (∀ p ∈ Δ', ∀ q ∈ χ p '' Z', lift p q ∈ Z' ∧ χ p (lift p q) = q) ∧
      (∀ p ∈ Δ',
        h912JoinedInverseV1 U₀ (direct p) (inverse p) ∧
        h912JoinedInverseV1 (Y₀ p) (inverse p) (direct p) ∧
        (∀ j h, opModIsAnalytic j (h1SymbolCone U₀) h →
          opModEqOn (h1SymbolCone Z') (read p h) (direct p h) ∧
          opModEqOn (h1SymbolCone (χ p '' Z')) (back p (direct p h)) h) ∧
        (∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
          opModEqOn (h1SymbolCone (χ p '' Z')) (back p h) (inverse p h) ∧
          opModEqOn (h1SymbolCone Z') (read p (inverse p h)) h) ∧
        ∀ w ∈ Z', ∃ X Y, IsOpen X ∧ χ p w ∈ X ∧ IsOpen Y ∧ w ∈ Y ∧
          (∀ j h, opModIsAnalytic j (h1SymbolCone U₀) h →
            opModEqOn (h1SymbolCone (Y ∩ Z')) (read p h) ((pair p w).1 h)) ∧
          ∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
            opModEqOn (h1SymbolCone (X ∩ χ p '' Z')) (back p h) ((pair p w).2 h)) ∧
      (∀ Δ, IsOpen Δ → Δ ⊆ Δ' →
        (∀ j (h : P → OpModSec), (∀ p ∈ Δ, opModIsAnalytic j (h1SymbolCone U₀) (h p)) →
          h4JointModuleFamilyV1 Δ U₀ j (fun p => e p (h p)) →
          h912JoinedEquationV1 Δ Z' j (fun p => read p (h p)) (fun p => direct p (h p))) ∧
        ∀ X, IsOpen X → X ⊆ U₀ → (∀ p ∈ Δ, X ⊆ χ p '' Z') →
        ∀ W', IsOpen W' → W' ⊆ St → (∀ p ∈ Δ, Y₀ p ⊆ W') →
        ∀ j h, h4JointModuleFamilyV1 Δ W' j h →
          (∀ p ∈ Δ, opModIsAnalytic j (h1SymbolCone X) (back p (h p)) ∧
            opModEqOn (h1SymbolCone X) (back p (h p)) (inverse p (h p))) ∧
          h912JoinedEquationV1 Δ X j (fun p => e p (back p (h p))) (fun p => g p (h p)) ∧
          h912JoinedEquationV1 Δ Z' j (fun p => read p (inverse p (h p))) h) ∧
      ∀ η : P → H3ModQ → H3ModQ,
        ContinuousOn (fun x : P × H3ModQ => η x.1 x.2) (Δ' ×ˢ U₀) →
        (∀ p ∈ Δ', LeftInvOn (η p) (χ p) St) →
        ∀ p ∈ Δ', ∀ w ∈ Z',
          lift p (χ p w) = w ∧
          ∃ Δ X, IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ Δ' ∧ IsOpen X ∧ χ p w ∈ X ∧ X ⊆ U₀ ∧
            ∀ s' ∈ Δ, X ⊆ χ s' '' Z' := by
  classical
  intro P Pt direct inverse Y₀ localData
  let pair := fun p w =>
    if h : (p,w) ∈ Δ' ×ˢ Z' then (localData ⟨(p,w),h⟩).choose else (id,id)
  have atPoint (x : Pt) : record x (pair x.val.1 x.val.2) ∧
      let p := x.val.1
      let w := x.val.2
      ∃ X Y, IsOpen X ∧ χ p w ∈ X ∧ IsOpen Y ∧ w ∈ Y ∧
        (∀ j h, opModIsAnalytic j (h1SymbolCone U₀) h →
          opModEqOn (h1SymbolCone Y) ((pair p w).1 h) (direct p h)) ∧
        ∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
          opModEqOn (h1SymbolCone X) ((pair p w).2 h) (inverse p h) := by
    dsimp only [pair]
    rw [dite_eq_left x.property]
    exact (localData x).choose_spec
  let lift := fun p q => if h : q ∈ χ p '' Z' then h.choose else q
  have select (p : P) (_hp : p ∈ Δ') (q) (hq : q ∈ χ p '' Z') :
      lift p q ∈ Z' ∧ χ p (lift p q) = q := by
    dsimp only [lift]
    rw [dite_eq_left hq]
    exact hq.choose_spec
  refine ⟨pair,lift,?_⟩
  intro read back
  have front (p : P) (hp : p ∈ Δ') (j h) (hh : opModIsAnalytic j (h1SymbolCone U₀) h) :
      opModEqOn (h1SymbolCone Z') (read p h) (direct p h) := by
    intro a x hx
    obtain ⟨_,_,_,_,_,mem,r,_⟩ := (atPoint ⟨(p,![x.1.1,x.1.2]),hp,hx.1⟩).2
    exact r j h hh a x ⟨mem,hx.2⟩
  have rear (p : P) (hp : p ∈ Δ') (j h) (hh : opModIsAnalytic j (h1SymbolCone (Y₀ p)) h) :
      opModEqOn (h1SymbolCone (χ p '' Z')) (back p h) (inverse p h) := by
    intro a x hx
    let q := (![x.1.1,x.1.2] : H3ModQ)
    have ok := select p hp q hx.1
    obtain ⟨X,_,_,mem,_,_,_,r⟩ := (atPoint ⟨(p,lift p q),hp,ok.1⟩).2
    exact r j h hh a x ⟨show q ∈ X from ok.2 ▸ (show χ p (lift p q) ∈ X from mem),hx.2⟩
  have onZ (p : P) (hp : p ∈ Δ') : Z' ⊆ Y₀ p := fun _ h => ⟨sz h,img p hp h⟩
  have onU (p : P) (hp : p ∈ Δ') : χ p '' Z' ⊆ U₀ := by
    rintro _ ⟨w,hw,rfl⟩
    exact img p hp hw
  have data (p : P) (hp : p ∈ Δ') :
      IsOpen (Y₀ p) ∧ χ p '' Y₀ p = U₀ ∧
      h912JoinedMapV1 (Y₀ p) U₀ (direct p) ∧ h912JoinedMapV1 U₀ (Y₀ p) (inverse p) ∧
      h912JoinedInverseV1 U₀ (direct p) (inverse p) ∧
      h912JoinedInverseV1 (Y₀ p) (inverse p) (direct p) ∧
      ∀ j h, opModIsAnalytic j (h1SymbolCone (Y₀ p)) h →
        opModEqOn (h1SymbolCone U₀) (e p (inverse p h)) (g p h) := by
    obtain ⟨oy,onto,b,c,cb,bc⟩ := localChart chart (sd hp) ou su
    obtain ⟨i,l,li,il⟩ := old p hp U₀ ou Subset.rfl
    exact ⟨oy,onto,compose b i,compose l c,
      cancelComp i l b c li cb,cancelComp c b l i bc il,fun j h hh => il j _ (c.1 j _ hh)⟩
  have round (p : P) (hp : p ∈ Δ') (j h) (hh : opModIsAnalytic j (h1SymbolCone (Y₀ p)) h) :
      opModEqOn (h1SymbolCone Z') (read p (inverse p h)) h := by
    obtain ⟨_,_,_,bw,_,right,_⟩ := data p hp
    exact chain (front p hp j _ (bw.1 j h hh))
      (fun a x hx => right j h hh a x ⟨onZ p hp hx.1,hx.2⟩)
  refine ⟨fun x => (atPoint x).1,select,?_,?_,inverseProducts chart od sd oz sz ou su img lift select⟩
  · intro p hp
    obtain ⟨_,_,fw,_,left,right,_⟩ := data p hp
    refine ⟨left,right,?_,fun j h hh => ⟨rear p hp j h hh,round p hp j h hh⟩,?_⟩
    · intro j h hh
      exact ⟨front p hp j h hh,chain (rear p hp j _ (fw.1 j h hh))
        (fun a x hx => left j h hh a x ⟨onU p hp hx.1,hx.2⟩)⟩
    · intro w hw
      obtain ⟨X,Y,ox,mx,oy,my,fr,ba⟩ := (atPoint ⟨(p,w),hp,hw⟩).2
      exact ⟨X,Y,ox,mx,oy,my,
        fun j h hh a x hx => (front p hp j h hh a x ⟨hx.1.2,hx.2⟩).trans
          (fr j h hh a x ⟨hx.1.1,hx.2⟩).symm,
        fun j h hh a x hx => (rear p hp j h hh a x ⟨hx.1.2,hx.2⟩).trans
          (ba j h hh a x ⟨hx.1.1,hx.2⟩).symm⟩
  · intro Δ oΔ sΔ
    constructor
    · intro j h hh he
      have hj := (chart.joint Δ U₀ Z' oΔ (sΔ.trans sd) ou su oz sz).1
        (fun p hp => img p (sΔ hp)) j _ he
      have eq (p) (hp : p ∈ Δ) := front p (sΔ hp) j (h p) (hh p hp)
      exact jsEq jets oΔ oz (joint_congr oΔ oz hj eq) eq
    · intro X ox sx covered W ow sw contains j h hh
      have input (p) (hp : p ∈ Δ) := jsRestrict (data p (sΔ hp)).1 (contains p hp) (hh.1 p hp)
      have eq (p) (hp : p ∈ Δ) : opModEqOn (h1SymbolCone X) (back p (h p)) (inverse p (h p)) :=
        fun a x hx => rear p (sΔ hp) j _ (input p hp) a x ⟨covered p hp hx.1,hx.2⟩
      have invAn (p) (hp : p ∈ Δ) : opModIsAnalytic j (h1SymbolCone X) (inverse p (h p)) :=
        jsRestrict ox sx ((data p (sΔ hp)).2.2.2.1.1 j _ (input p hp))
      have backAn (p) (hp : p ∈ Δ) := fibre_congr (invAn p hp) (eq p hp)
      have oldeq (p) (hp : p ∈ Δ) : opModEqOn (h1SymbolCone X) (e p (back p (h p))) (g p (h p)) := by
        have i := (old p (sΔ hp) X ox sx).1
        have onU₀ := (data p (sΔ hp)).2.2.2.2.2.2 j _ (input p hp)
        exact chain (i.2 j _ _ (backAn p hp) (invAn p hp) (eq p hp))
          (fun a x hx => onU₀ a x ⟨sx hx.1,hx.2⟩)
      have onto (p) (hp : p ∈ Δ) : X ⊆ χ p '' W :=
        (covered p hp).trans (image_mono ((onZ p (sΔ hp)).trans (contains p hp)))
      have joint := (chart.joint Δ X W oΔ (sΔ.trans sd) ox (sx.trans su) ow sw).2 onto j h hh
      refine ⟨fun p hp => ⟨backAn p hp,eq p hp⟩,jsEq jets oΔ ox (joint_congr oΔ ox joint oldeq) oldeq,?_⟩
      by_cases ne : Δ.Nonempty
      · obtain ⟨p,hp⟩ := ne
        have fwd := jsJointRestrict oz ((onZ p (sΔ hp)).trans (contains p hp)) hh
        have eq' (s) (hs : s ∈ Δ) := round s (sΔ hs) j _ (input s hs)
        exact jsEq jets oΔ oz (joint_congr oΔ oz fwd eq') eq'
      · have empty : h4JointModuleFamilyV1 Δ Z' j h := by
          refine ⟨fun _ hp => (ne ⟨_,hp⟩).elim,fun _ _ hx => (ne ⟨_,hx.1⟩).elim,?_⟩
          intro K W' _ sk _ _
          exact ⟨1,1,zero_le_one,zero_lt_one,fun _ hp => (ne ⟨_,sk hp⟩).elim⟩
        have eq' (s) (hs : s ∈ Δ) := round s (sΔ hs) j _ (input s hs)
        exact jsEq jets oΔ oz (joint_congr oΔ oz empty eq') eq'

end

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 7000 in
/-- Restrict the supplied reading, keeping its two diagonal comparisons,
frames and physical windows. Compose the three matched inverse pairs,
then apply joint analytic transport to the two glued direct readings. -/
theorem S_9_12_module_direct_v1_projective_v1_v1 (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_module_direct_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a₁ Tin Rrad D₀' Λ O sites F B₀ P Q z Lam
    δ Out leg label s r B M₀ ch Ω St Ss χ f g V₁ D G H A k₁ Δ' Z' i e eInv direct inverse
    chart od sub sd oz sz valid Pt legAt ht n R₁ R₂ outer mid W Z P₁ P₂ UR US TR TS
    a₀ b₀ v u cR cS reading U₀ ou ov su img X₀ L₀ K₀ small record Y₀
  have old (p : P) (hp : p ∈ Δ') (X) (ox : IsOpen X) (sx : X ⊆ U₀) :
      let S := h1SymbolCone X
      carries S S (e p) ∧ carries S S (eInv p) ∧
      cancels S (eInv p) (e p) ∧ cancels S (e p) (eInv p) := by
    obtain ⟨ho,base⟩ := valid p hp
    have localMod : OpIsLocallyStandardModuleAtV2 (Q p) 0 := by
      have data : OpIsLocallyStandardModuleV2 (Q p) := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨_,hn,_,h,_⟩ := data
      exact h _ (mem_of_mem_nhds hn)
    exact oldChart localMod (ch.chosen _ base) ox (sx.trans ov)
  refine glue jets chart od sd oz sz ou su img old record ?_
  intro x
  let p := x.val.1
  let w := x.val.2
  let q := χ p w
  let Lg := legAt x
  let a := outer x (a₀ x)
  let b := mid x (b₀ x)
  let l := Lg.srcRef a
  let M := Lg.cTo.FMod a b ∘ (Q p).tauMod 0 l i
  have hp : p ∈ Δ' := x.property.1
  have hw : w ∈ Z' := x.property.2
  have hq : (![q 0,q 1] : H3ModQ) = q := vec_eta q
  have test : X₀ x ∩ U₀ ∈ 𝓝 (![q 0,q 1] : H3ModQ) := by
    rw [hq]
    exact inter_mem (small x).1 (ou.mem_nhds (img p hp hw))
  obtain ⟨Y,N,Hs,T,X,L,K,R,h⟩ :=
    reading x _ test (L₀ x) (small x).2.1 (K₀ x) (small x).2.2
  have h₁ := h.2.2.2.2.2.2.2.2.2
  have ang := h₁.2.2.2.2.2.2.2.2.2
  have lift := ang.2.2.2.2.2.2.2.2.2
  have pairs := lift.2.2.2.2
  have win := pairs.2.2.2
  have ops := win.2.2.2.2.2.2.2.2.2
  have frames := ops.2.2.2.2.2.2.2.2.2
  obtain ⟨Fv,Tv,modData⟩ := frames.2.2.2.2.2
  let Rv := Tv ∘ Fv
  let Yt := h912JoinedDomainV1 St χ X p
  let Xi := h1SymbolCone X
  let Xt := h1SymbolCone K
  let Yc := h1SymbolCone Yt
  let toStd := direct p ∘ Rv
  let fromStd := M ∘ inverse p
  have ox : IsOpen X := ang.2.2.2.1
  have sx₀ : X ⊆ X₀ x ∩ U₀ := ang.2.2.2.2.2.2.1
  have sx : X ⊆ U₀ := sx₀.trans inter_subset_right
  have qx : q ∈ X := hq ▸ (show (![q 0,q 1] : H3ModQ) ∈ X from ang.1)
  have wy : w ∈ Yt := ⟨sz hw,qx⟩
  have sy : Yt ⊆ Y₀ p := fun _ h' => ⟨h'.1,sx h'.2⟩
  obtain ⟨oy,onto,fw,bw,bf,fb⟩ := localChart chart (sd hp) ox (sx.trans su)
  obtain ⟨ie,le',li,il⟩ := old p hp X ox sx
  have iso := modData.2.2.2.2.2 _ _ _ pairs.1 pairs.2.1 pairs.2.2.1
  have mr : carries Xi Xt M := ⟨fun j t ht' => (iso.2.2.1 j t ht').1,iso.1⟩
  have rm : carries Xt Xi Rv := ⟨fun j t ht' => (iso.2.2.2 j t ht').1,iso.2.1⟩
  have rmM : cancels Xi Rv M := fun j t ht' => (iso.2.2.1 j t ht').2
  have mRv : cancels Xt M Rv := fun j t ht' => (iso.2.2.2 j t ht').2
  have fi : carries Xi Yc (direct p) := compose fw ie
  have gi : carries Yc Xi (inverse p) := compose le' bw
  have gf : cancels Xi (inverse p) (direct p) := cancelComp ie le' fw bw li bf
  have fg : cancels Yc (direct p) (inverse p) := cancelComp bw fw le' ie fb il
  have toMap : carries Xt Yc toStd := compose fi rm
  have fromMap : carries Yc Xt fromStd := compose mr gi
  have fr (j t) (ht' : opModIsAnalytic j Xi t) :
      opModEqOn Yc (toStd (M t)) (direct p t) :=
    fi.2 j _ _ (rm.1 j _ (mr.1 j t ht')) ht' (rmM j _ ht')
  have frStd (j t) (ht' : opModIsAnalytic j Xi t) :
      opModEqOn Yc (toStd (M (eInv p t))) (f p t) :=
    chain (fr j _ (le'.1 j t ht')) (fw.2 j _ _ (ie.1 j _ (le'.1 j t ht')) ht' (il j _ ht'))
  have ba (j t) (ht' : opModIsAnalytic j Yc t) :
      opModEqOn Xi (Rv (fromStd t)) (inverse p t) :=
    rmM j _ (gi.1 j t ht')
  refine ⟨(toStd ∘ M,Rv ∘ fromStd),?_,X,Yt,ox,qx,oy,wy,
    fun j t ht' => fr j t (jsRestrict ox sx ht'),fun j t ht' => ba j t (jsRestrict oy sy ht')⟩
  refine ⟨Y,N,Hs,T,X,L,K,R,Fv,Tv,rfl,
    ⟨ox,ang.2.2.2.2.1,ang.2.2.2.2.2.1,sx₀,ang.2.2.2.2.2.2.2.1,
      ang.2.2.2.2.2.2.2.2.1,qx,ang.2.1,ang.2.2.1,oy,wy,onto⟩,
    h.1,⟨h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,lift.1,lift.2.1,lift.2.2.1,
      lift.2.2.2.1,pairs.1,pairs.2.1,pairs.2.2.1⟩,
    ⟨win.1,win.2.1,win.2.2.1,win.2.2.2.1,win.2.2.2.2.1,win.2.2.2.2.2.1,
      win.2.2.2.2.2.2.1,win.2.2.2.2.2.2.2.1,win.2.2.2.2.2.2.2.2.1⟩,
    ⟨frames.2.1,frames.2.2.1,frames.2.2.2.1,frames.2.2.2.2.1⟩,
    ⟨ops.2.2.2.2.1,ops.2.2.2.2.2.1,ops.2.2.2.2.2.2.1,ops.2.2.2.2.2.2.2.1⟩,
    ops.2.2.2.1,ops.2.2.2.2.2.2.2.2.1,?_,mr,rm,rmM,mRv,toMap,fromMap,
    cancelComp rm mr fi gi mRv gf,cancelComp gi fi mr rm fg rmM,gf,fg,
    fun j t ht' => ⟨fr j t ht',frStd j t ht'⟩,?_,
    ch.gr_forward _ (valid p hp).2 X ox (sx.trans ov),frStd 0 _ modData.1,?_⟩
  · intro j t ht'
    have diag := (modData.2.2.2.1 j t ht').2.2.2.2
    exact ⟨diag.1,diag.2.1⟩
  · intro j t ht'
    have eq := ba j t ht'
    exact ⟨eq,chain (ie.2 j _ _ (rm.1 j _ (fromMap.1 j t ht')) (gi.1 j t ht') eq)
      (il j _ (bw.1 j t ht'))⟩
  · intro j m H' ha
    constructor
    · intro t ht'
      have ap := frames.1.filtered m j H' t ha ht'
      have semi := ((modData.2.2.2.1 j t ht').2.2.2.2.2.2.2 m H' ha).2
      have fa := mr.1 _ _ ap
      have right := fibre_congr fa (reverseEq semi)
      exact ⟨semi,chain (reverseEq (toMap.2 (m+j) _ _ fa right semi)) (fr _ _ ap)⟩
    · intro t ht'
      have back := modData.2.2.2.2.1 j t ht'
      have ap := frames.1.filtered m j H' (Rv t) ha back.1
      have eq := back.2.2 m H' ha
      exact ⟨eq,fi.2 (m+j) _ _ (fibre_congr ap eq) ap eq⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
