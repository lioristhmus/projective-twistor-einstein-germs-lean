module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_uniform_mixed_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_associators_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem constant_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma rt912_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩


private lemma rt912_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma rt912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma rt912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (rt912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma gt912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩

private lemma zeroFamily {Ω : Set (Fin 0 → ℂ)} {U : Set F1PhasePt}
    {m : ℤ} {P : (Fin 0 → ℂ) → F1ZSym}
    (op : IsOpen Ω) (o : IsOpen U) (c : f1IsConic U)
    (fibre : ∀ p ∈ Ω, f1ZIsAnalytic m U (P p)) : f4FamilyIsAnalytic m Ω U P := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · refine ⟨⟨op,o,c,fun _ h => h.elim,fun _ => ⟨fun _ h => h.1.elim,fun _ h => h.elim⟩⟩,
      fun K _ _ sub _ _ => ⟨1,1,zero_le_one,one_pos,fun _ h => (sub h).elim⟩⟩
  have e : P = fun _ => P p := funext fun q => congrArg P (Subsingleton.elim q p)
  rw [e]
  exact constant_family op (fibre p hp)

private lemma fixedEdge {Ω : Set E} {S W : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {k : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S W f k) {p : E} (hp : p ∈ Ω) :
    h912ForwardEdgeV1 (univ : Set (Fin 0 → ℂ)) S W (fun _ => f p) (fun _ => k p) := by
  refine ⟨isOpen_univ,h.srcOpen,h.srcConic,h.tgtOpen,h.tgtConic,?_,
    fun _ _ => h.homog p hp,fun _ _ => h.maps p hp,fun _ _ => h.sheaf p hp,?_⟩
  · exact h.cont.comp (f := fun z : (Fin 0 → ℂ) × F1PhasePt => (p,z.2))
      (continuous_const.prodMk continuous_snd).continuousOn (fun _ h => ⟨hp,h.2⟩)
  intro B X Y ob _ ox cx sx oy cy sy m n P a
  apply zeroFamily ob oy cy
  intro q hq
  exact ((h.sheaf p hp X Y ox cx sx oy cy sy (m q hq)).2.2.2.2.1 n (P q) (rt912_fibre a hq)).1

private lemma fixedGauge (jets : T_h_5_finite_analytic_jets_v1) {Ω : Set E} {S W : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {A a : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (h : H4OriginGaugeV6 Ω S W f A a U) {p : E} (hp : p ∈ Ω) :
    H4OriginGaugeV6 (univ : Set (Fin 0 → ℂ)) S W (fun _ => f p) (fun _ => A p)
      (fun _ => a p) (fun _ => U p) := by
  have k := fixedEdge h.old hp
  refine ⟨k,fixedEdge h.new hp,fun _ _ => h.unit p hp,constant_family isOpen_univ (h.unit p hp).1,
    constant_family isOpen_univ (rt912_fibre h.adjoint hp),
    ⟨fun _ _ => h.gauge.sections p hp,?_⟩,fun _ _ => h.unique p hp⟩
  intro B X Y ob sub ox cx sx oy cy sy m n P aP
  have A' := k.transport B X Y ob sub ox cx sx oy cy sy m n P aP
  have h' : ∀ q ∈ B, f1ZEqOn Y (A p (P q)) (g5Ad (U p) n (a p (P q))) :=
    fun q hq => h.gauge.sections p hp X Y ox cx sx oy cy sy (m q hq) n (P q) (rt912_fibre aP hq)
  exact rt912_eq jets A' (rt912_family_congr A' h') h'

theorem S_h_4_uniform_mixed_associator_v6_v1
    (comp : T_h_4_mixed_origin_associators_v6)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_uniform_mixed_associator_v6 := by
  intro D ι κ _ _ O Z l m n Δ₁ Δ₂ Δ₃ A₁ M₁ N₁ S₁ A₂ M₂ N₂ S₂ A₃ M₃ N₃ S₃ U V R
    a b c f Co Cz X Y good
  obtain ⟨_,_,_,_,_,_,i₁,z₁,o₁,j₁,φ₁,u,_⟩ := a
  obtain ⟨_,_,_,_,_,_,i₂,z₂,o₂,j₂,φ₂,v,_⟩ := b
  obtain ⟨_,_,_,_,_,win,i₃,z₃,o₃,j₃,φ₃,r,_⟩ := c
  have fixed : ∀ {b : D} {μ ν : ℂ}, H3OriginAlgebraV4 μ (O b) → H3OriginAlgebraV4 ν (Z b) →
      b ∈ Δ₁ → b ∈ Δ₂ → b ∈ Δ₃ →
      ∀ z, good b z → ∃ W : Set F1PhasePt, IsOpen W ∧ f1IsConic W ∧ z ∈ W ∧
        W ⊆ (O b).O3Op l.i m.i n.i ∩ A₁ ∩ A₃ ∧
        g5IsNormalizedUnitary W (X b) ∧ g5IsNormalizedUnitary W (Y b) ∧
        f1ZEqOn W (X b) (Y b) ∧ f1ZEqOn W (f1ZAdjoint 0 (X b)) (f1ZAdjoint 0 (Y b)) := by
    intro b μ ν ho hz h₁ h₂ h₃ z h
    have u₀ : g5IsNormalizedUnitary ((O b).O3Op l.i m.i n.i) (Co b) :=
      ho.1.2.2.2.2.2.2.2.1 l.i m.i n.i
    have v₀ : g5IsNormalizedUnitary ((Z b).O3Op l.j m.j n.j) (Cz b) :=
      hz.1.2.2.2.2.2.2.2.1 l.j m.j n.j
    have cp := @comp (Fin 0 → ℂ) ι κ _ _ (fun _ => O b) (fun _ => Z b)
      l.i m.i n.i l.j m.j n.j (fun _ => μ) (fun _ => ν) univ univ univ univ univ
      ((O b).O3Op l.i m.i n.i) ((Z b).O3Op l.j m.j n.j)
      A₁ M₁ N₁ S₁ A₂ M₂ N₂ S₂ A₃ M₃ N₃ S₃
      (fun _ => l.g b) (fun _ => m.g b) (fun _ => n.g b)
      (fun _ => l.k b) (fun _ => m.k b) (fun _ => n.k b)
      (fun _ => U b) (fun _ => V b) (fun _ => R b)
      (fun _ _ => ho) (fun _ _ => hz)
      (fun _ _ => Subset.rfl) (constant_family isOpen_univ u₀.1)
      (fun _ _ => Subset.rfl) (constant_family isOpen_univ v₀.1)
      ⟨fixedEdge i₁ h₁,fixedEdge z₁ h₁,fixedEdge o₁ h₁,fixedEdge j₁ h₁,
        fun _ _ => φ₁ b h₁,fixedGauge jets u h₁⟩
      ⟨fixedEdge i₂ h₂,fixedEdge z₂ h₂,fixedEdge o₂ h₂,fixedEdge j₂ h₂,
        fun _ _ => φ₂ b h₂,fixedGauge jets v h₂⟩
      ⟨fixedEdge i₃ h₃,fixedEdge z₃ h₃,fixedEdge o₃ h₃,fixedEdge j₃ h₃,
        fun _ _ => φ₃ b h₃,fixedGauge jets r h₃⟩
      (fun _ _ => (win b h₃).2.2.1) (fun _ _ => (win b h₃).2.2.2)
      0 trivial trivial trivial trivial trivial z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    obtain ⟨B,W,_,_,_,_,_,hb,hw,_,_,_,_,_,_,sub,_,_,_,_,_,_,_,_,_,an,_,_,units,eq,aa,_⟩ := cp
    exact ⟨W,an.1.2.1,an.1.2.2.1,hw,sub,(units 0 hb).2.2.2.1,(units 0 hb).2.2.2.2,
      eq.1 0 hb,aa.1 0 hb⟩
  refine ⟨@fixed,?_⟩
  intro Λ Λ' Δ W sub alg all co
  have od := co.1.1
  have ow := co.1.2.1
  have cw := co.1.2.2.1
  have e₁ : Δ ⊆ Δ₁ := fun _ h => (sub h).1.1
  have e₂ : Δ ⊆ Δ₂ := fun _ h => (sub h).1.2
  have e₃ : Δ ⊆ Δ₃ := fun _ h => (sub h).2
  rcases Δ.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · have empty (A : D → F1ZSym) : f4FamilyIsAnalytic 0 Δ W A := by
      subst Δ
      exact ⟨⟨isOpen_empty,ow,cw,fun _ h => h.elim,fun _ => ⟨fun _ h => h.1.elim,fun _ h => h.elim⟩⟩,
        fun _ _ _ k _ _ => ⟨1,1,zero_le_one,one_pos,fun _ h => (k h).elim⟩⟩
    subst Δ
    exact ⟨rt912_eq jets (empty _) (empty _) (fun _ a => a.elim),
      rt912_eq jets (empty _) (empty _) (fun _ a => a.elim)⟩
  have sw : W ⊆ A₁ := fun z h => (all b hb z h).2.2.1
  have ao := gt912_narrow u.joint od e₁ ow cw sw
  let I := N₁ ∩ A₂
  have oi : IsOpen I := o₁.srcOpen.inter o₂.tgtOpen
  have ci : f1IsConic I := fun z h d hd =>
    ⟨o₁.srcConic z h.1 d hd,o₂.tgtConic z h.2 d hd⟩
  have av := gt912_narrow v.joint od e₂ oi ci inter_subset_right
  have ph := o₁.transport Δ I W od e₁ oi ci inter_subset_left ow cw sw
    (fun p hp z hz => ⟨o₁.maps p (e₁ hp) (sw hz),(all p hp z hz).2.2.2.1⟩) 0 V av
  have xx : f4FamilyIsAnalytic 0 Δ W X :=
    mul.2.2.2.1 0 0 Δ W _ _ (mul.2.2.2.1 0 0 Δ W _ _ ao ph) co
  have both : ∀ p ∈ Δ, ∀ z ∈ W, ∃ E : Set F1PhasePt, z ∈ E ∧
      f1ZEqOn E (X p) (Y p) ∧ f1ZEqOn E (f1ZAdjoint 0 (X p)) (f1ZAdjoint 0 (Y p)) := by
    intro p hp z hz
    obtain ⟨E,_,_,ze,_,_,_,eq,ad⟩ := fixed (alg p hp).1 (alg p hp).2
      (e₁ hp) (e₂ hp) (e₃ hp) z (all p hp z hz)
    exact ⟨E,ze,eq,ad⟩
  have e : ∀ p ∈ Δ, f1ZEqOn W (X p) (Y p) := by
    intro p hp d z hz
    obtain ⟨E,ze,eq,_⟩ := both p hp z hz
    exact eq d z ze
  have yy := rt912_family_congr xx e
  refine ⟨rt912_eq jets xx yy e,rt912_eq jets (adj _ _ _ xx) (adj _ _ _ yy) ?_⟩
  intro p hp d z hz
  obtain ⟨E,ze,_,ad⟩ := both p hp z hz
  exact ad d z ze

end ProjectiveTwistorEinsteinGerms.Cards
end
