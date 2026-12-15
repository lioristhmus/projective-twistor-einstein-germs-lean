module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_buffered_contact_descent_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology Matrix


set_option maxHeartbeats 1500000

private theorem bcd_inv {t : ℂ} (ht : t ≠ 0) (y : P9Pt) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext j
  fin_cases j <;> simp [f1PhaseToContact, f1ContactToPhase, ht, mul_div_cancel_left₀]

private theorem bcd_at (z : F1PhasePt) (hz : z.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact z := by
  have hy (j : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z
  have hp (j : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hz
  · exact (hp 2).div (hp 0) hz
  · exact hy 2

private theorem bcd_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem bcd_ap {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : F × F1PhasePt) (h : u.2 ∈ f1ConicSector) :
    AnalyticAt ℂ (fun v : F × F1PhasePt => (v.1,f1PhaseToContact v.2)) u :=
  analyticAt_fst.prod ((bcd_at u.2 h).comp (f := Prod.snd) analyticAt_snd)

private theorem bcd_closed {F : Type} [NormedAddCommGroup F]
    (A : Set F) (W U V : Set P9Pt) (g : F → P9Pt → P9Pt)
    (T : F → Set P9Pt)
    (hu : IsOpen U) (hv : IsOpen V)
    (hg : ContinuousOn (fun z : F × P9Pt => g z.1 z.2) (A ×ˢ closure W))
    (hT : ∀ s ∈ A, T s = {z ∈ U | z ∈ W ∧ g s z ∈ V})
    (hcl : ∀ s ∈ A, ∀ x ∈ U, ∀ y ∈ V,
      (∃ u : ℕ → P9Pt, (∀ n, u n ∈ T s) ∧ Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n => g s (u n)) atTop (𝓝 y)) → x ∈ T s ∧ g s x = y)
    (s : F) (hs : s ∈ A) (x y : P9Pt) (hx : x ∈ U) (hy : y ∈ V)
    (hne : ¬ (x ∈ T s ∧ g s x = y)) :
    ∃ P Q : Set (F × P9Pt), IsOpen P ∧ IsOpen Q ∧ (s,x) ∈ P ∧ (s,y) ∈ Q ∧
      ∀ p ∈ P, ∀ q ∈ Q, p.1 ∈ A → ¬ (p.2 ∈ T p.1 ∧ g p.1 p.2 = q.2) := by
  let B := {t : (F × P9Pt) × (F × P9Pt) |
    t.1.1 ∈ A ∧ t.1.2 ∈ T t.1.1 ∧ g t.1.1 t.1.2 = t.2.2}
  have hnot : ((s,x),(s,y)) ∉ closure B := by
    intro h
    obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp h
    have hz' (n) : (z n).1 ∈ A ×ˢ closure W := by
      have hm := (hz n).2.1
      rw [hT _ (hz n).1] at hm
      exact ⟨(hz n).1,subset_closure hm.2.1⟩
    have h₁ : Tendsto (fun n => (z n).1) atTop (𝓝 (s,x)) :=
      (continuous_fst.tendsto _).comp hlim
    have h₂ : Tendsto (fun n => (z n).2) atTop (𝓝 (s,y)) :=
      (continuous_snd.tendsto _).comp hlim
    have hx' : x ∈ closure W :=
      isClosed_closure.mem_of_tendsto ((continuous_snd.tendsto _).comp h₁) (Eventually.of_forall fun n => (hz' n).2)
    have eq : g s x = y := by
      have hh := (hg (s,x) ⟨hs,hx'⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨h₁,Eventually.of_forall hz'⟩)
      apply tendsto_nhds_unique hh
      exact ((continuous_snd.tendsto _).comp h₂).congr' (Eventually.of_forall fun n => (hz n).2.2.symm)
    obtain ⟨u,hu',hl⟩ := mem_closure_iff_seq_limit.mp hx'
    have hj : Tendsto (fun n => (s,u n)) atTop (𝓝[A ×ˢ closure W] (s,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hl,
        Eventually.of_forall fun n => ⟨hs,subset_closure (hu' n)⟩⟩
    have hi : Tendsto (fun n => g s (u n)) atTop (𝓝 y) := by
      rw [← eq]
      exact (hg (s,x) ⟨hs,hx'⟩).tendsto.comp hj
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((hl.eventually (hu.mem_nhds hx)).and (hi.eventually (hv.mem_nhds hy)))
    have ht := tendsto_add_atTop_nat N
    exact hne (hcl s hs x hx y hy ⟨fun m => u (m+N),fun m => by
      rw [hT s hs]
      exact ⟨(hN _ (Nat.le_add_left N m)).1,hu' _,(hN _ (Nat.le_add_left N m)).2⟩,
      hl.comp ht,hi.comp ht⟩)
  obtain ⟨P,hP,Q,hQ,hsub⟩ := mem_nhds_prod_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hnot)
  exact ⟨interior P,interior Q,isOpen_interior,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hP,mem_interior_iff_mem_nhds.mpr hQ,
    fun a ha b hb hA hB => (hsub (a := (a,b)) ⟨interior_subset ha,interior_subset hb⟩)
      (subset_closure ⟨hA,hB⟩)⟩

theorem S_h_1_buffered_contact_descent_v1_v1 : T_h_1_buffered_contact_descent_v1 := by
  intro k ι param O U L F X C H T hA hU hL ho hd
  have sub (i j) : H i j ⊆ param ×ˢ closure (L i j) := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    change z ∈ (X s).OY i j at hz
    rw [(ho _ hs).2.2.1 i j] at hz
    exact ⟨hs,subset_closure hz.2.1⟩
  have ao (i j) : IsOpen (H i j) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨s,z⟩ hz
    obtain ⟨hs,hm⟩ := hz
    change z ∈ (X s).OY i j at hm
    rw [(ho _ hs).2.2.1 i j] at hm
    have hh := (hd i j).1 (s,z) ⟨hs,subset_closure hm.2.1⟩
    filter_upwards [(hA.prod ((hU i).inter (hL i j))).mem_nhds
      (show (s,z) ∈ param ×ˢ (U i ∩ L i j) from ⟨hs,hm.1,hm.2.1⟩),
      hh.continuousAt.preimage_mem_nhds ((hU j).mem_nhds hm.2.2)] with p hp hi
    refine ⟨hp.1,?_⟩
    change p.2 ∈ (X p.1).OY i j
    rw [(ho _ hp.1).2.2.1]
    exact ⟨hp.2.1,hp.2.2,hi⟩
  have lift (u : F × F1PhasePt) : AnalyticAt ℂ (fun v : F × F1PhasePt => v.2.2 0) u :=
    (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ F F1PhasePt)).analyticAt u
  refine ⟨ao,fun i j l m => ((ao i j).inter (ao i l)).inter (ao i m),
    fun i j => (hd i j).1.mono (sub i j),?_,?_,?_,?_,?_,?_⟩
  · intro i j
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    exact inter_mem ((lift u).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (show u.2.2 0 ≠ (0 : ℂ) from hu.1)))
      ((bcd_ap u hu.1).continuousAt.preimage_mem_nhds ((ao i j).mem_nhds hu.2))
  · intro i j u hu
    refine ⟨hu.2.1,?_⟩
    rw [(ho _ hu.2.1).2.2.2.1]
    exact ⟨hu.1,hu.2.2⟩
  · intro i j s q hq c hc
    change (s,q) ∈ T i j at hq
    refine ⟨show (c • q.2) 0 ≠ 0 from mul_ne_zero hc hq.1,?_⟩
    change (s, f1PhaseToContact (q.1,c • q.2)) ∈ H i j
    rw [bcd_scale q c hc]
    exact hq.2
  · intro i j p hp
    refine ⟨1,one_ne_zero,one_ne_zero,?_⟩
    change (p.1,f1PhaseToContact (f1ContactToPhase p.2 1)) ∈ H i j
    rw [bcd_inv one_ne_zero]
    exact hp
  · intro i j u hu
    let f := fun v : F × F1PhasePt => (v.1,f1PhaseToContact v.2)
    let g := fun v : F × F1PhasePt =>
      (X v.1).cY i j (f1PhaseToContact v.2) * (v.2.2 0)⁻¹ * (X v.1).u1Shift i j (f1PhaseToContact v.2)
    have hc := ((hd i j).2.1 (f u) (sub i j hu.2)).comp (f := f) (bcd_ap u hu.1)
    have ht := ((hd i j).2.2 (f u) (sub i j hu.2)).comp (f := f) (bcd_ap u hu.1)
    have hg : AnalyticAt ℂ g u := (hc.mul ((lift u).inv hu.1)).mul ht
    apply hg.congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hA.mem_nhds (show u.1 ∈ param from hu.2.1))] with v hv
    rw [(ho _ hv).2.2.2.2]
    simp only [f1UnitOfNeg1,neg_ne_zero.mpr (one_ne_zero : (1 : ℤ) ≠ 0),↓reduceIte]
    rfl
  intro V E U' C' α β _ _ _ _ _ _ _ a Tin R D l sites G he u v a₁ a₂ Q heq hne ha hb
  let s := u.val.1.1
  have hs : s ∈ param := he ▸ ha.1
  have hx : a₁.2 ∈ U a₁.1 := by
    rw [← (ho s hs).2.1]
    exact ha.2
  have hy : a₂.2 ∈ U a₂.1 := by
    rw [← (ho s hs).2.1]
    dsimp only [s]
    rw [heq]
    exact hb.2
  obtain ⟨W,Z,hw,hz,hu,hv,hdis⟩ :=
    bcd_closed param (L a₁.1 a₂.1) (U a₁.1) (U a₂.1)
      (fun t => (X t).phiY a₁.1 a₂.1) (fun t => (X t).OY a₁.1 a₂.1)
      (hU _) (hU _) (hd _ _).1.continuousOn (fun t ht => (ho t ht).2.2.1 _ _)
      (fun t ht => by
        have Ht := (ho t ht).1
        rw [(ho t ht).2.1] at Ht
        exact Ht.2.2.2.2.2.2.2 _ _)
      s hs a₁.2 a₂.2 hx hy hne
  have hv' : (v.val.1.1,a₂.2) ∈ Z := by rw [← heq]; exact hv
  refine ⟨Subtype.val ⁻¹' W,Subtype.val ⁻¹' Z,hw.preimage continuous_subtype_val,
    hz.preimage continuous_subtype_val,hu,hv',?_⟩
  intro p hp q hq _
  exact hdis p.val hp q.val hq (he ▸ p.property.1)

end ProjectiveTwistorEinsteinGerms.Cards

end
