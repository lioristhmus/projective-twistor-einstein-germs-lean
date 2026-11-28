module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology
open Set

theorem S_6_3_compact_sky_analytic_inverse_v1.main {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : E → F) (K : Set E) (compact : IsCompact K) (embedded : InjOn M K)
    (analytic : ∀ x ∈ K, AnalyticAt ℂ M x)
    (regular : ∀ x ∈ K, ∃ L : E ≃L[ℂ] F, HasFDerivAt M (L : E →L[ℂ] F) x) :
    ∃ (U : Set E) (V : Set F) (G : F → E), IsOpen U ∧ K ⊆ U ∧
      IsOpen V ∧ M '' K ⊆ V ∧ V ⊆ M '' U ∧ MapsTo G V U ∧
      LeftInvOn G M U ∧ RightInvOn G M V ∧ AnalyticOnNhd ℂ G V := by
  classical
  have charts (x : E) (hx : x ∈ K) :
      ∃ e : OpenPartialHomeomorph E F, (∀ y, e y = M y) ∧
        x ∈ e.source ∧ AnalyticAt ℂ e.symm (M x) := by
    obtain ⟨L,hL⟩ := regular x hx
    have strict : HasStrictFDerivAt M (L : E →L[ℂ] F) x :=
      hL.fderiv ▸ (analytic x hx).hasStrictFDerivAt
    let e := strict.toOpenPartialHomeomorph M
    have mem : x ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
    exact ⟨e,fun _ => rfl,mem,e.analyticAt_symm' mem (analytic x hx) hL.fderiv⟩
  let good := {p : E × E | M p.1 = M p.2 → p.1 = p.2}
  have pairs : K ×ˢ K ⊆ interior good := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases same : x = y
    · subst y
      obtain ⟨e,he,hs,_⟩ := charts x hx
      have n := e.open_source.mem_nhds hs
      filter_upwards [prod_mem_nhds n n] with p hp
      intro eq
      apply e.injOn hp.1 hp.2
      simpa only [he] using eq
    · have ne : M x ≠ M y := fun h => same (embedded hx hy h)
      have h₁ : ContinuousAt (fun p : E × E => M p.1) (x,y) :=
        (analytic x hx).continuousAt.comp continuous_fst.continuousAt
      have h₂ : ContinuousAt (fun p : E × E => M p.2) (x,y) :=
        (analytic y hy).continuousAt.comp continuous_snd.continuousAt
      have diff : ∀ᶠ p : E × E in 𝓝 (x,y), M p.1 - M p.2 ≠ 0 :=
        (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr ne)
      exact diff.mono fun p h e => False.elim (h (sub_eq_zero.mpr e))
  obtain ⟨S,T,hS,hT,KS,KT,sub⟩ :=
    generalized_tube_lemma compact compact isOpen_interior pairs
  let U := S ∩ T
  have hu : IsOpen U := hS.inter hT
  have ku : K ⊆ U := subset_inter KS KT
  have uj : InjOn M U := by
    intro x hx y hy eq
    have h : (x,y) ∈ interior good := sub (show (x,y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩)
    exact (show (x,y) ∈ good from interior_subset h) eq
  let G := Function.invFunOn M U
  have left : LeftInvOn G M U := uj.leftInvOn_invFunOn
  let V := interior (M '' U) ∩ {y | AnalyticAt ℂ G y}
  have imCore : M '' K ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he,hs,back⟩ := charts x hx
    let O := e '' (e.source ∩ U)
    have ho : IsOpen O := e.isOpen_image_source_inter hu
    have mo : M x ∈ O := ⟨x,⟨hs,ku hx⟩,he x⟩
    have inc : O ⊆ M '' U := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,hz.2,(he z).symm⟩
    refine ⟨(interior_maximal inc ho) mo, back.congr ?_⟩
    filter_upwards [ho.mem_nhds mo] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [e.left_inv hz.1,he,left hz.2]
  have subV : V ⊆ M '' U := fun _ h => interior_subset h.1
  exact ⟨U,V,G,hu,ku,isOpen_interior.inter (isOpen_analyticAt ℂ G),imCore,subV,
    fun y hy => Function.invFunOn_mem (subV hy),left,
    fun y hy => Function.invFunOn_eq (subV hy),fun y hy => hy.2⟩

theorem S_6_3_compact_sky_analytic_inverse_v1 : T_6_3_compact_sky_analytic_inverse :=
  @S_6_3_compact_sky_analytic_inverse_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
