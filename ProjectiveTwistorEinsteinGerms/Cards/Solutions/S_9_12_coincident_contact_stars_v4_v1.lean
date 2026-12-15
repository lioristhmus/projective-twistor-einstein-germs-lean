module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coincident_contact_stars_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_contact_quantization_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

private theorem inStar {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (T : Fin n → Set Z) (a : Fin n) : closure (T a) ⊆ h4ClosedStar T a := by
  intro y hy
  have h : (closure (T a) ∩ closure (T a)).Nonempty := ⟨y, hy, hy⟩
  exact Set.mem_iUnion.mpr ⟨a, by rw [ite_eq_left h]; exact hy⟩

private theorem openCoord
    {P Z : Type} [TopologicalSpace P] [TopologicalSpace Z]
    {S : Set Z} (hS : IsOpen S)
    {D : Set P} {C : Set ↥D}
    (coord : ↥S ≃ₜ ↥C) (G : Set P) (hG : IsOpen G) :
    IsOpen {z | ∃ hz : z ∈ S, (coord ⟨z,hz⟩).val.val ∈ G} := by
  have hc : Continuous (fun w : ↥S => (coord w).val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp coord.continuous
  have he : {z | ∃ hz : z ∈ S, (coord ⟨z,hz⟩).val.val ∈ G} =
      (Subtype.val : ↥S → Z) '' {w : ↥S | (coord w).val.val ∈ G} := by
    ext z
    constructor
    · rintro ⟨hz,ha⟩
      exact ⟨⟨z,hz⟩,ha,rfl⟩
    · rintro ⟨w,ha,rfl⟩
      exact ⟨w.property,ha⟩
  rw [he]
  exact hS.isOpenMap_subtype_val _ (hG.preimage hc)


private lemma phaseOne : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
  apply Continuous.prodMk
  · exact continuous_pi fun a => by fin_cases a <;> dsimp [f1ContactToPhase] <;> fun_prop
  · exact continuous_pi fun a => by fin_cases a <;> dsimp [f1ContactToPhase] <;> fun_prop

private lemma allHeights {V : Set F1PhasePt} (hV : f1IsConic V)
    {y : P9Pt} (hy : f1ContactToPhase y 1 ∈ V) {v : ℂ} (hv : v ≠ 0) :
    f1ContactToPhase y v ∈ V := by
  have he : f1ContactToPhase y v =
      ((f1ContactToPhase y 1).1, v • (f1ContactToPhase y 1).2) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [f1ContactToPhase]
  rw [he]
  exact hV _ hy _ hv

private lemma reserve {Z I J : Type} [TopologicalSpace Z] [Finite I] [Finite J]
    {x : Z} (chart : I → Set Z) (ho : ∀ i, IsOpen (chart i))
    (core : J → Set Z) (hc : ∀ j, IsClosed (core j))
    (D : J → Set Z) (hD : ∀ j, x ∈ core j → D j ∈ 𝓝 x)
    (A : Set Z) (hA : A ∈ 𝓝 x)
    (packet : I → I → Set Z → Prop)
    (hsite : ∀ i j, x ∈ chart i → x ∈ chart j →
      ∃ N ∈ 𝓝 x, ∀ M ⊆ N, packet i j M) :
    ∃ N : Set Z, IsOpen N ∧ x ∈ N ∧ N ⊆ A ∧
      (∀ j, (N ∩ core j).Nonempty → x ∈ core j ∧ N ⊆ D j) ∧
      (∀ i, x ∈ chart i → N ⊆ chart i) ∧
      ∀ i j, x ∈ chart i → x ∈ chart j → packet i j N := by
  classical
  let Active := {i // x ∈ chart i}
  have pair (i j : Active) := hsite i.val j.val i.property j.property
  choose N hn hp using pair
  have h₁ : ∀ᶠ z in 𝓝 x, ∀ j, (z ∈ core j → x ∈ core j) ∧ (x ∈ core j → z ∈ D j) :=
    Filter.eventually_all.mpr fun j => by
      by_cases h : x ∈ core j
      · exact Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ D j from hD j h) fun _ hy => ⟨fun _ => h, fun _ => hy⟩
      · exact ((hc j).isOpen_compl.eventually_mem h).mono fun y hy =>
          ⟨fun h' => (hy h').elim, fun h' => (h h').elim⟩
  have h₂ : ∀ᶠ z in 𝓝 x, ∀ i : Active, z ∈ chart i.val ∧ ∀ j : Active, z ∈ N i j :=
    Filter.eventually_all.mpr fun i => ((ho i.val).eventually_mem i.property).and
      (Filter.eventually_all.mpr fun j => hn i j)
  obtain ⟨M,sub,hm,hx⟩ := mem_nhds_iff.mp (inter_mem hA (inter_mem h₁ h₂))
  refine ⟨M,hm,hx,fun _ h => (sub h).1,?_,?_,?_⟩
  · rintro j ⟨z,hz,hy⟩
    have h := ((sub hz).2.1 j).1 hy
    exact ⟨h, fun _ ha => ((sub ha).2.1 j).2 h⟩
  · exact fun i hi _ hz => ((sub hz).2.2 ⟨i,hi⟩).1
  · intro i j hi hj
    exact hp ⟨i,hi⟩ ⟨j,hj⟩ M fun _ hz => ((sub hz).2.2 ⟨i,hi⟩).2 ⟨j,hj⟩

set_option maxHeartbeats 1000000 in
theorem S_9_12_coincident_contact_stars_v4_v1
    (full : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (old : T_9_12_old_contact_quantization_v4) :
    T_9_12_coincident_contact_stars_v4 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F sep P S
  obtain ⟨r, q, π, _, hgraph, _, _, _, hrep, W, _, keep, hT, data⟩ := full F sep
  let Z := ↥W
  let w := fun u : ↥S => (⟨q u,keep u⟩ : Z)
  obtain ⟨H, hS, _, _, hAll, hK, hread, hroot, _, two, _⟩ := data
  refine ⟨Z, inferInstance, inferInstance, H, w, hS, hK, hread, hroot, ?_, ?_⟩
  · intro u v
    obtain ⟨hu,eu⟩ := hrep u
    obtain ⟨hv,ev⟩ := hrep v
    let ru := h4c2dRetainedSkyReadV1 O u.val
    let rv := h4c2dRetainedSkyReadV1 O v.val
    rw [show w u = w v ↔ q u = q v from Subtype.ext_iff, eu, ev]
    exact (Quotient.eq).trans
      (hgraph ru.1 rv.1 ⟨(u.val.1.1,ru.2),hu⟩ ⟨(v.val.1.1,rv.2),hv⟩)
  intro packet J _ core A B hclosed hA hB
  have atPoint (u : ↥S) (i j : ι) (hi : w u ∈ H.chart i) (hj : w u ∈ H.chart j) :
      ∃ N ∈ 𝓝 (w u), ∀ M ⊆ N, packet i j M := by
    let x := (H.coord i ⟨w u,hi⟩).val.val
    let y := (H.coord j ⟨w u,hj⟩).val.val
    have rel := (H.same i j ⟨w u,hi⟩ ⟨w u,hj⟩).mp rfl
    have hpar : x.1 ∈ F.param := (H.coord i ⟨w u,hi⟩).val.property.1
    have he : (x.1,(O x.1.1 x.1.2).phiY i j x.2) = y := Prod.ext rel.1 rel.2.2
    obtain ⟨Ωq,Ω',Us,Ut,Ur,Ui,K,Ki,hq,hsub,hΩ,hx,hs,ho,hc,hsec,hto,htc,hro,hrc,
      hio,hic,hrs,hit,hGi,hGj,hm,htail⟩ :=
      old F i j F.param x.1 x.2 F.param_open hpar ⟨hpar,rel.2.1⟩
        univ univ isOpen_univ isOpen_univ (mem_univ _) (mem_univ _)
    have hxy := (hm x.1 hx).2 1 one_ne_zero
    let C₁ := Ω' ×ˢ ((fun z => f1ContactToPhase z 1) ⁻¹' Ui)
    let C₂ := (fun z : P × P9Pt => f1ContactToPhase z.2 1) ⁻¹' Ur
    have hy : y ∈ C₂ := by rw [← he]; exact hxy.2
    have ho₁ := openCoord (H.chart_open i) (H.coord i) C₁ (hΩ.prod (hio.preimage phaseOne))
    have ho₂ := openCoord (H.chart_open j) (H.coord j) C₂
      (hro.preimage (phaseOne.comp continuous_snd))
    refine ⟨_, (ho₁.inter ho₂).mem_nhds ⟨⟨hi,hx,hxy.1⟩,⟨hj,hy⟩⟩, ?_⟩
    intro M hM
    refine ⟨Ωq,Ω',Us,Ut,Ur,Ui,K,Ki,hq,hsub,hΩ,hs,ho,hc,hsec,hto,htc,hro,hrc,hio,hic,
      hrs,hit,fun _ h => (hGi h).1,fun _ h => (hGj h).1,?_,htail⟩
    intro z hz
    obtain ⟨⟨hi',h₁⟩,⟨hj',h₂⟩⟩ := hM hz
    have eq := (H.same i j ⟨z,hi'⟩ ⟨z,hj'⟩).mp rfl
    exact ⟨hi',hj',eq.1,h₁.1,eq.2.1,eq.2.2,fun _ hv =>
      ⟨allHeights hic h₁.2 hv,allHeights hrc h₂ hv⟩⟩
  have hbase : Set.range w ⊆ ⋃ i, H.chart i := fun z _ => hAll z
  have hcov : ∀ i, IsOpen (H.chart i) ∧ H.chart i ⊆ H.chart (id i) :=
    fun i => ⟨H.chart_open _, Subset.rfl⟩
  obtain ⟨m, U, tag, _, hU, hs⟩ := two id id H.chart H.chart hcov hcov hbase hbase
  let X : J ⊕ Fin m → Set Z := Sum.elim core (h4ClosedStar U)
  have hX (j) : IsClosed (X j) := by
    cases j with
    | inl j => exact hclosed j
    | inr b => exact (hs b).2.1.isClosed
  let Y := fun u : ↥S => Sum.elim (B u) (fun b : Fin m => H.chart (tag b))
  have hY (u : ↥S) (t) : w u ∈ X t → Y u t ∈ 𝓝 (w u) := by
    cases t with
    | inl j => exact hB u j
    | inr b => exact fun h => (H.chart_open _).mem_nhds (((hs b).2.2.2 h).1)
  choose N ho hn ha hAB hch hp using fun u =>
    reserve H.chart H.chart_open X hX (Y u) (hY u) (A u) (hA u) packet (atPoint u)
  have sel (u : ↥S) : ∃ i, N u ⊆ H.chart i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hAll (w u))
    exact ⟨i,hch u i hi⟩
  choose i hi using sel
  obtain ⟨f,hf⟩ := hK.elim_finite_subcover N ho
    (by rintro _ ⟨u,rfl⟩; exact mem_iUnion.mpr ⟨u,hn u⟩)
  have hfi : Set.range w ⊆ ⋃ b : ↥f, N b.val := by
    intro z hz
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hf hz)
    obtain ⟨hub,hN⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨u,hub⟩,hN⟩
  obtain ⟨n,T,l,c,hT',hc⟩ := two tag (fun b : ↥f => i b.val) U (fun b => N b.val)
    (fun a => ⟨(hs a).1, fun _ hy => ((hs a).2.2.2 (inStar U a (subset_closure hy))).1⟩)
    (fun b => ⟨ho _, hi _⟩) hU hfi
  refine ⟨n,T,fun a => tag (l a),fun a => (c a).val,fun a => N (c a).val,hT',?_⟩
  intro a
  let u := (c a).val
  have hN : h4ClosedStar T a ⊆ N u := fun _ hy => ((hc a).2.2.1 hy).2
  refine ⟨(hc a).1, (hc a).2.1, fun _ hy => ((hc a).2.2.2 hy).1,ho u,hn u,hN,ha u,?_,?_,hp u⟩
  · rintro j ⟨z,hz,hj⟩
    exact hAB u (.inl j) ⟨z,hN hz,hj⟩
  · rintro b hmeet
    have meet : (N u ∩ h4ClosedStar U (l b)).Nonempty := by
      obtain ⟨y,hya,hyb⟩ := hmeet
      exact ⟨y,hN (inStar T a hya),
        inStar U (l b) (subset_closure (((hc b).2.2.1 (inStar T b hyb)).1))⟩
    have h := hAB u (.inr (l b)) meet
    exact ⟨((hs (l b)).2.2.2 h.1).1,h.2,
      fun _ hz => mem_iUnion.mpr ⟨b, by rw [ite_eq_left hmeet]; exact hz⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
