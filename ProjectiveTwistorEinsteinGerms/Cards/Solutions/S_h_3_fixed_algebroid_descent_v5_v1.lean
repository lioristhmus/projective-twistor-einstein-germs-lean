module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_algebroid_descent_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_flattened_associator_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_one_parent_descent_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology Matrix

/-- The finite selection can be made once, with a positive buffer in the
full product metric. This also works when an overlap has empty core. -/
private lemma compactWindows {X A : Type} [PseudoMetricSpace X] (K : Set X)
    (V : A → Set X) (P : X → A → Prop) (hc : IsCompact K)
    (h : ∀ z ∈ K, ∃ a, P z a ∧ IsOpen (V a) ∧ z ∈ V a) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (s : Finset ↥K) (w : ↥K → A),
      (∀ a ∈ s, P a.1 (w a)) ∧
      (∀ z ∈ K, ∃ a ∈ s, closedBall z δ ⊆ V (w a)) := by
  classical
  have h' : ∀ z : ↥K, ∃ a, P z a ∧ IsOpen (V a) ∧ (z:X) ∈ V a :=
    fun z => h z z.property
  choose w hw using h'
  have rad : ∀ z : ↥K, ∃ r : ℝ, 0 < r ∧ ball (z:X) r ⊆ V (w z) :=
    fun z => Metric.isOpen_iff.mp (hw z).2.1 z (hw z).2.2
  choose r pos sub using rad
  let U := fun z : ↥K => ball (z:X) (r z / 2)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (pos _))⟩)
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a : ↥s, δ < r a.1 / 2 :=
    eventually_all.mpr fun a =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (pos a.1)))
  filter_upwards [small] with δ hδ
  refine ⟨s,w,fun a _ => (hw a).1,?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hmem,hza⟩ := mem_iUnion.mp ha
  refine ⟨a,hmem,?_⟩
  intro y hy
  apply sub a
  rw [mem_ball]
  exact (dist_triangle y z (a:X)).trans_lt
    ((add_lt_add ((mem_closedBall.mp hy).trans_lt (hδ ⟨a,hmem⟩)) (mem_ball.mp hza)).trans_eq
      (add_halves (r a)))

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]


private lemma oldAction (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    {A X : Set F1PhasePt} {V : Set H3ModQ} {z t : ℝ} {W : Set ((ℂ × ℂ) × ℂ)}
    {Ui Uk : Set F1PhasePt} {φ L M N : F1ZSym → F1ZSym}
    {a b c u : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)} {τ : OpModSec → OpModSec}
    (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t)
    (hi : Ui = h3Tube V z t)
    (p : f1IsLocalOpMap X A φ u) (l : f1IsLocalOpMap A Ui L a)
    (s : f1IsLocalOpMap X Uk M b) (r : f1IsLocalOpMap Uk X N c)
    (hs : ∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (N (M Q)) Q)
    (tr : h4IsOpModSemiOn Uk W (h1SymbolCone V) h4GermStdModAct h4GermStdModAct
      (fun P => L (φ (N P))) τ) :
    h4IsOpModSemiOn X W (h1SymbolCone V)
      (fun P => h4GermStdModAct (M P)) (fun P => h4GermStdModAct (L P)) φ τ := by
  subst Ui
  obtain ⟨cong,add,smul,an,act⟩ := tr
  refine ⟨cong,add,smul,an,?_⟩
  intro m d P v hP hv
  have ms := (s.2.2.2.2.1 m P hP).1
  have ns := (r.2.2.2.2.1 m _ ms).1
  have img := (l.2.2.2.2.1 m _ (p.2.2.2.2.1 m P hP).1).1
  have img' := (l.2.2.2.2.1 m _ (p.2.2.2.2.1 m _ ns).1).1
  have eq := l.1 _ _ (p.1 _ _ (hs m P hP))
  have he := (base.2.2.1 _ _ img.2.1 img.2.2.1
    (coneOpen hV) (coneStable V) (coneLift hz ht)).1 m d _ _ _ _ img' img
    (an d v hv) (an d v hv) eq (fun _ _ _ => rfl)
  exact fun k q hq => (act m d _ v ms hv k q hq).trans (he k q hq)

private lemma changeTwice (s t u : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord t u (p1p1Coord s t z) = p1p1Coord s u z := by
  have eq (a b c : Bool) (x : ℂ) :
      p1FactorCoord b c (p1FactorCoord a b x) = p1FactorCoord a c x := by
    cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
  exact Prod.ext (eq s.1 t.1 u.1 z.1) (eq s.2 t.2 u.2 z.2)

private lemma ratioLaw {a b c u v w : ℂ} (h : a * b = c) (hv : v ≠ 0) :
    c * u / w = a * u / v * (b * v / w) := by
  rw [← h, div_mul_div_comm, show a * u * (b * v) = v * (a * b * u) by ring,
      mul_div_mul_left _ _ hv]

theorem S_h_3_fixed_algebroid_descent_v5_v1
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (act : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flat : T_h_3_flattened_associator_v5)
    (one : T_h_3_one_parent_descent_v5) :
    T_h_3_fixed_algebroid_descent_v5 := by
  classical
  intro D ι α I _ _ _ _ O ref lift lower back g i k Ω Vs Vt zs ts zt tt Φ ΦInv χInv scale K
    send rev move value regular Old Tile Good hK hOld h
  let W : Tile → Set ((D × MPt) × H3ModQ) := fun a => a.1 ×ˢ a.2.2.2.1
  have hpiece : ∀ e, ∀ z ∈ K e, ∃ a, Good e z a ∧ IsOpen (W a) ∧ z ∈ W a := by
    intro e z hz
    obtain ⟨o,c,V,A,B,p₁,p₂,p₃,p₄,hΦ,hI,hχ,hχi,hlam,hJ,hb,hp,hop,hopi,hpair,hf,hr⟩ := h e
    obtain ⟨om,hq⟩ := (hK e).2 hz
    obtain ⟨U,T,S,R,Z,Θ,s,t,r,f,b,
      a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,
      a20,a21,a22,a23,a24,a25,a26,hw,hm,hfwd,hrev,glue⟩ :=
      one (D × MPt) (Ω e) z.1 (Vs e) (Vt e) z.2 (zs e) (ts e) (zt e) (tt e)
        (Φ e) (ΦInv e) (move (i e) (k e)) (χInv e) (scale e) (value (i e) (k e))
        (send (i e) (k e)) (rev (i e) (k e))
        o om c V A B hq p₁ p₂ p₃ p₄ hΦ hI hχ hχi hlam hJ hb hp hop hopi hpair
        (fun B' ob sb X Y m P ox cx sx oy cy sy hmap =>
          chain (D × MPt) B' X Y m P (lower (k e))
            (fun μ => (O μ.1).phiOp (ref (i e)) (ref (k e))) (lift (i e)) oy cy
            (hf B' ob sb X Y m ox cx sx oy cy sy hmap))
        (fun B' ob sb X Y m P ox cx sx oy cy sy hmap =>
          chain (D × MPt) B' Y X m P (lower (i e))
            (fun μ => back μ.1 (ref (i e)) (ref (k e))) (lift (k e)) ox cx
            (hr B' ob sb X Y m ox cx sx oy cy sy hmap))
    refine ⟨(U,T,S,R,Z,Θ,s,t,r,f,b), ?_, a1.prod a20, a2, a22⟩
    refine ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,
      a20,a21,a22,a23,a24,a25,a26,hw,hm,hfwd,hrev,?_,?_⟩
    · intro μ hμ A X pa pk rk Y ia kc Ui Uk oa ca sa ox cx sx hmap hl hs hi he
      have hom := (hOld e μ (a3 hμ)).2.1 ia kc X A ox cx sx oa ca sa hmap
      obtain ⟨_,_,_,_,hc,hp',_,_,_,semi,_⟩ := hw μ hμ
      exact oldAction act a20 a24 a24 rfl hom hl hs hi he
        (semi S R s t r r a8 a11 a20 a23 a16 a17 a18 a19 a24 a25 a24 a26 hc hp')
    intro μ hμ V₀ V₁ V₂ V₃ z₀ t₀ z₁ t₁ z₂ t₂ z₃ t₃ q
      Ui Uk₀ Uk Wi₀ Wi Wk
      sI sK₀ sK hq' zI tI zK₀ tK₀ zK tK hχik hχki hχ₀ hΦ₀
      pzi₀ pti₀ zI₀ tI₀ oI₀ sI₀ oI oK₀ cK₀ nK₀ ssK oK pzi pti pzk₀ ptk₀ lz lt hΦik hΦki
    have pair := glue μ hμ V₀ V₁ V₂ V₃ z₀ t₀ z₁ t₁ z₂ t₂ z₃ t₃ q
      sI sK₀ sK hq' zI tI zK₀ tK₀ zK tK hχik hχki hχ₀ hΦ₀
      pzi₀ pti₀ zI₀ tI₀ oI₀ sI₀ oI oK₀ cK₀ nK₀ ssK oK pzi pti pzk₀ ptk₀ lz lt hΦik hΦki
    refine ⟨pair.1,?_⟩
    intro j Vj zj tj Φij Φjk τij τjk X Y Z₀ pa rb pb rc lamij
      A ia jb kc χij c₁ c₂ sky C ψij ψjk Jij Jjk Uj Wj
      hVj hzj htj hab hbc opab opbc
      oX cX sX oY cY sY oZ cZ sZ₀ hX hY hZ₀ hpa hLa hRb hLb hRc hLR
      smab smbc hx syma symb ai aj ak nn₁ nn₂ ng
    obtain ⟨alg,loc,asc,root,coord⟩ := hOld e μ (a3 hμ)
    have fOld := flat ι A ia jb kc X Y Z₀ Ui Uj Uk
      (lift (i e) μ) (lower j μ) (lift j μ) (lower (k e) μ) pa rb pb rc
      alg loc asc oX cX sX oY cY sY oZ cZ sZ₀ hX hY hZ₀ hpa hLa hRb hLb hRc hLR
    have den : move j (k e) μ (χij q) = move (i e) (k e) μ q := by
      exact congrArg (fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ))
        (changeTwice c₁ c₂ (A.modPatch kc) (q 0,q 1))
    have hrt := root ia jb kc c₁ (q 0,q 1) ai aj ak
    rw [coord jb kc c₁ c₂ (q 0,q 1) nn₁ nn₂ aj ak] at hrt
    have hrval : value (i e) (k e) μ q = Jij q * Jjk (χij q) := by
      have hqk := ratioLaw (u := g (i e) μ q) (w := g (k e) μ (move j (k e) μ (χij q))) hrt ng
      conv_lhs =>
        change _ * _ / g (k e) μ (move (i e) (k e) μ q)
        rw [← den]
      exact hqk
    refine ⟨fOld.1,?_⟩
    exact pair.2 Vj zj tj Φij Φjk ψij ψjk τij τjk C χij lamij Jij Jjk
      hVj hzj htj hab hbc opab opbc fOld.1 fOld.2 smab smbc hx syma symb hrval
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e, ∃ (s : Finset ↥(K e)) (w : ↥(K e) → Tile),
      (∀ a ∈ s, Good e a.1 (w a)) ∧
      (∀ z ∈ K e, ∃ a ∈ s, closedBall z δ ⊆ W (w a)) :=
    eventually_all.mpr fun e => compactWindows (K e) W (Good e) (hK e).1 (hpiece e)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (pos.and all).exists

end ProjectiveTwistorEinsteinGerms.Cards
end
