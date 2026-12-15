module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_contact_chain_buffers_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


private lemma h1_buf_graph {A E : Type} [TopologicalSpace A] [TopologicalSpace E]
    {p : E} {B : E → A} {x y : E → P9Pt} {F : A → P9Pt → P9Pt} {U : Set P9Pt}
    (hB : ContinuousAt B p) (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hF : x p ∈ closure U → ContinuousAt (fun s : A × P9Pt => F s.1 s.2) (B p,x p))
    (h : ∃ᶠ s in 𝓝 p, x s ∈ closure U ∧ F (B s) (x s) = y s) :
    x p ∈ closure U ∧ F (B p) (x p) = y p := by
  have hu : x p ∈ closure U := by
    by_contra hn
    obtain ⟨s,⟨hs,_⟩,hs'⟩ := (h.and_eventually (hx.eventually
      (isClosed_closure.isOpen_compl.eventually_mem hn))).exists
    exact hs' hs
  refine ⟨hu,?_⟩
  have hf : ContinuousAt (fun s => F (B s) (x s)) p := (hF hu).comp (f := fun s => (B s,x s)) (x := p) (hB.prodMk hx)
  by_contra hne
  have he : ∀ᶠ s in 𝓝 p, F (B s) (x s) ≠ y s :=
    (hf.prodMk hy).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem hne)
  obtain ⟨s,⟨_,hs⟩,hs'⟩ := (h.and_eventually he).exists
  exact hs' hs

theorem S_h_1_uniform_contact_chain_buffers_v1_v1 :
    T_h_1_uniform_contact_chain_buffers_v1 := by
  intro A _ ι _ M K D φ G hM hK hφ hGo hcore
  classical
  let E := A × ((P9Pt × P9Pt) × (P9Pt × P9Pt))
  let b : E → A := Prod.fst
  let z : E → P9Pt := fun s => s.2.1.1
  let x : E → P9Pt := fun s => s.2.1.2
  let y : E → P9Pt := fun s => s.2.2.1
  let w : E → P9Pt := fun s => s.2.2.2
  have hb : Continuous b := continuous_fst
  have hz : Continuous z := continuous_snd.fst.fst
  have hx : Continuous x := continuous_snd.fst.snd
  have hy : Continuous y := continuous_snd.snd.fst
  have hw : Continuous w := continuous_snd.snd.snd
  let Test (i j l m : ι) := {s : E |
    z s ∈ closure (D i j) → φ i j (b s) (z s) = x s →
    x s ∈ closure (D j l) → φ j l (b s) (x s) = y s →
    z s ∈ closure (D i m) → φ i m (b s) (z s) = w s → (b s,z s) ∈ G i j l m}
  have core (i j l m : ι) :
      M ×ˢ ((K ×ˢ K) ×ˢ (K ×ˢ K)) ⊆ interior (Test i j l m) := by
    intro t ht
    rw [mem_interior_iff_mem_nhds]
    by_contra hneg
    have hf : ∃ᶠ s in 𝓝 t, z s ∈ closure (D i j) ∧ φ i j (b s) (z s) = x s ∧
        x s ∈ closure (D j l) ∧ φ j l (b s) (x s) = y s ∧
        z s ∈ closure (D i m) ∧ φ i m (b s) (z s) = w s ∧ (b s,z s) ∉ G i j l m := by
      exact fun h => hneg (h.mono fun s hs h₁ e₁ h₂ e₂ h₃ e₃ =>
        Classical.byContradiction fun hn => hs ⟨h₁,e₁,h₂,e₂,h₃,e₃,hn⟩)
    have h1 := h1_buf_graph (F := φ i j) (U := D i j) (hb.continuousAt (x := t))
      hz.continuousAt hx.continuousAt (hφ i j _ ht.1 _) (hf.mono fun _ h => ⟨h.1,h.2.1⟩)
    have h2 := h1_buf_graph (F := φ j l) (U := D j l) (hb.continuousAt (x := t))
      hx.continuousAt hy.continuousAt (hφ j l _ ht.1 _) (hf.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩)
    have h3 := h1_buf_graph (F := φ i m) (U := D i m) (hb.continuousAt (x := t))
      hz.continuousAt hw.continuousAt (hφ i m _ ht.1 _) (hf.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩)
    have hm : (b t,z t) ∈ G i j l m := hcore i j l m _ ht.1 _ ht.2.1.1 _ ht.2.1.2
      _ ht.2.2.1 _ ht.2.2.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    obtain ⟨s,hs,hs'⟩ := (hf.and_eventually
      ((hb.prodMk hz).continuousAt.eventually ((hGo i j l m).eventually_mem hm))).exists
    exact hs.2.2.2.2.2.2 hs'
  let Good := ⋂ i, ⋂ j, ⋂ l, ⋂ m, interior (Test i j l m)
  have ho : IsOpen Good := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun m => isOpen_interior
  have hin : M ×ˢ ((K ×ˢ K) ×ˢ (K ×ˢ K)) ⊆ Good := fun _ h => mem_iInter.mpr fun i =>
    mem_iInter.mpr fun j => mem_iInter.mpr fun l => mem_iInter.mpr fun m => core i j l m h
  have h2 := hK.prod hK
  obtain ⟨B,U,hBo,hUo,hMB,hKU,hsub⟩ := generalized_tube_lemma hM (h2.prod h2) ho hin
  obtain ⟨V,W,hVo,hWo,hV,hW,hVW⟩ := generalized_tube_lemma h2 h2 hUo hKU
  obtain ⟨V₁,V₂,h₁o,h₂o,h₁,h₂,he⟩ :=
    generalized_tube_lemma hK hK (hVo.inter hWo) (subset_inter hV hW)
  refine ⟨B,V₁ ∩ V₂,hBo,hMB,h₁o.inter h₂o,subset_inter h₁ h₂,?_⟩
  intro i j l m a ha z' hz' x' hx' y' hy' w' hw'
  have h : (a,((z',x'),(y',w'))) ∈ Good :=
    hsub ⟨ha,hVW ⟨(he ⟨hz'.1,hx'.2⟩).1,(he ⟨hy'.1,hw'.2⟩).2⟩⟩
  exact interior_subset (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp h i) j) l) m)

end ProjectiveTwistorEinsteinGerms.Cards

end
