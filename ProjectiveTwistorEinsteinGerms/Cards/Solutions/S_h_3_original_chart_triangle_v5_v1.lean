module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_chart_triangle_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_open_embedding_v5
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

private lemma reconstruct (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> rfl
  · have ht : q.2 0 ≠ 0 := hq
    fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ ht]

private lemma window (native : T_h_3_native_open_embedding_v5)
    {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {O : D → IndependentOperatorTuple ι} {i : ι} {a : H3JointVertexV5 (D × MPt)}
    {μ : D × MPt} {x : F1PhasePt} {U : Set F1PhasePt}
    (h : H3VertexRealizesV5 O i a) (m : μ ∈ a.W)
    (mx : x ∈ U) (sub : U ⊆ h3Tube a.V a.z a.θ) :
    ∃ p : OpenPartialHomeomorph F1PhasePt F1PhasePt,
      (p : F1PhasePt → F1PhasePt) = a.f μ ∧ U ⊆ p.source ∧
      f1IsSheafLocalOpMap p.target U (a.up μ) p ∧
      f1IsSheafLocalOpMap U p.target (a.down μ) p.symm ∧
      (∀ B V, IsOpen B → f1IsConic B → B ⊆ p.target →
        IsOpen V → f1IsConic V → V ⊆ U → MapsTo p V B → MapsTo p.symm B V →
        ∀ n Q, f1ZIsAnalytic n B Q → f1ZEqOn B (a.down μ (a.up μ Q)) Q) := by
  obtain ⟨N,V,_,hm,_,_,_,_,_,action⟩ :=
    native a.W _ a.old a.f a.r a.up a.down h.pair h.maps μ m x (sub mx)
      (fun _ => Set.univ) (fun _ _ _ _ _ _ => mem_univ _) (Eventually.of_forall fun _ => mem_univ _)
  obtain ⟨p,he,hr,hs,ht,_⟩ := action μ hm
  refine ⟨p,he,hs.symm ▸ sub,?_,?_,?_⟩
  · rw [he]
    intro B V ob cb sb ov cv sv mv
    exact h.pair.localize μ m B V ob cb (sb.trans ht) ov cv (sv.trans sub) mv
  · rw [hr]
    intro B V ob cb sb ov cv sv mv
    exact h.pair.localize' μ m B V ob cb (sb.trans sub) ov cv (sv.trans ht) mv
  · intro B V ob cb sb ov cv sv mv mr
    rw [he] at mv
    rw [hr] at mr
    exact (h.pair.cancel μ m B V ob cb (sb.trans ht) ov cv (sv.trans sub) mv mr).1

theorem S_h_3_original_chart_triangle_v5_v1
    (native : T_h_3_native_open_embedding_v5) : T_h_3_original_chart_triangle_v5 := by
  intro D ι _ _ _ O μ ia jb kc a b c Di Dj Dk xi xj xk F G H Y R T sub cone proj atY cov
    ha hb hc ma mb mc qai qbj qck da db dc fij fjk fik
  obtain ⟨pa,ea,sa,la,_⟩ := window native ha ma qai da
  obtain ⟨pb,eb,sb,lb,lb',cancel⟩ := window native hb mb qbj db
  obtain ⟨pc,ec,sc,_,lc,_⟩ := window native hc mc qck dc
  have triple (u : F1PhasePt) (hu : u ∈ Y.OOp ia jb) (hv : u ∈ Y.OOp ia kc) :
      u ∈ Y.O3Op ia jb kc := by
    let y := f1PhaseToContact u
    have hq : u ∈ f1ConicSector := cone ia (sub _ _ hu)
    have hY : y ∈ Y.UY ia := (atY.2.1 ia jb).2 (proj _ _ hu)
    have hy : y ∈ Y.OY ia ia := (atY.2.2.1 ia).1.symm ▸ hY
    have e : atlasCoord Y.phiY (ia,y) ia = f1PhaseToContact u := (atY.2.2.1 ia).2 y hY
    have h := cov (ia,y) (u.2 0) hq hy (proj _ _ hu) (proj _ _ hv)
    rwa [e,reconstruct u hq] at h
  refine ⟨pa,pb,pc,⟨sa,?_,?_⟩,⟨sb,?_,?_⟩,⟨sc,?_,?_⟩,?_,?_,?_,la,lb',lb,lc,cancel⟩
  · rw [ea]
    exact fun x hx => triple _ (fij x hx).1 (fik x hx).1
  · rw [ea]
    exact fun x hx => ha.pair.scales _ ma _ (da hx)
  · rw [eb]
    exact fun x hx => (fjk x hx).1
  · rw [eb]
    exact fun x hx => hb.pair.scales _ mb _ (db hx)
  · rw [ec]
    exact fun _ hx => hc.subset μ mc (hc.maps μ mc (dc hx))
  · rw [ec]
    exact fun x hx => hc.pair.scales _ mc _ (dc hx)
  · rw [ea,eb]
    exact fun x hx _ => (fij x hx).2
  · rw [eb,ec]
    exact fun x hx _ => (fjk x hx).2
  · rw [ea,ec]
    exact fun x hx _ => (fik x hx).2

end ProjectiveTwistorEinsteinGerms.Cards
end
