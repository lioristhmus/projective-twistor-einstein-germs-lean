module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_whole_sky_neighbourhood_v5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology

private lemma margin_open_v5 {X : Type} [TopologicalSpace X] {x : X} {f : X → ℂ}
    {lo hi : ℝ} (hlo : 0 < lo) (hf : ContinuousAt f x)
    (h₁ : lo ≤ ‖f x‖) (h₂ : ‖f x‖ ≤ hi) :
    ∀ᶠ z in 𝓝 x, lo/2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ hi+1 := by
  have hmem := hf.norm.eventually (Ioo_mem_nhds (show lo/2 < ‖f x‖ by linarith)
    (show ‖f x‖ < hi+1 by linarith))
  exact hmem.mono fun z hz => ⟨hz.1.le,hz.2.le⟩

private lemma stable_fibre_v5 {X Y : Type} [NormedAddCommGroup X] [TopologicalSpace Y]
    {K : Set (X × Y)} (hc : IsCompact K) (p : X × Y → X → Prop)
    (he : ∀ z ∈ K, ∀ᶠ w : (X × Y) × X in 𝓝 (z,0), p w.1 (w.1.1 + w.2)) :
    ∀ᶠ v : X in 𝓝 0, ∀ z ∈ K, p z (z.1+v) := by
  let D : Set ((X × Y) × X) := {w | p w.1 (w.1.1+w.2)}
  have hd : K ×ˢ ({0} : Set X) ⊆ interior D := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    change v = 0 at hv
    subst v
    exact mem_interior_iff_mem_nhds.mpr (he z hz)
  obtain ⟨W,U,_,ho,hkw,h0,hu⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior hd
  filter_upwards [ho.mem_nhds (h0 (mem_singleton (0 : X)))] with v hv z hz
  have hd : (z,v) ∈ D := interior_subset (hu (show (z,v) ∈ W ×ˢ U from ⟨hkw hz,hv⟩))
  exact hd

theorem S_h_3_whole_sky_neighbourhood_v5_v1 : T_h_3_whole_sky_neighbourhood_v5 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites H A
  obtain ⟨lo,hi,hlo,hlh,hM⟩ := H.base.root_margins
  let P := fun (c : α) (z : H1PassivePointV1 k × H3ModQ) (t : H1PassivePointV1 k) =>
    let i := A.index c
    let Z := (A.line c).frame
    t ∈ A.X c ∧
    (O t.1.1 t.1.2).modPatch i = (O z.1.1.1 z.1.1.2).modPatch i ∧
    lo/2 ≤ ‖Z.line (t,z.2) 1‖ ∧ ‖Z.line (t,z.2) 1‖ ≤ hi+1 ∧
    lo/2 ≤ ‖Z.relativeSquare (t,z.2)‖ ∧ ‖Z.relativeSquare (t,z.2)‖ ≤ hi+1 ∧
    lo/2 ≤ ‖Z.baseFrame t‖ ∧ ‖Z.baseFrame t‖ ≤ hi+1
  have hnear : ∀ᶠ v : H1PassivePointV1 k in 𝓝 0, ∀ c, ∀ z ∈ H.base.rootCore c,
      P c z (z.1+v) := by
    rw [eventually_all]
    intro c
    apply stable_fibre_v5 (H.base.rootCore_compact c) (P c)
    intro z hz
    let Z := (A.line c).frame
    have hz' : z ∈ A.X c ×ˢ A.V c := (H.base.rootCore_actual c hz).2
    obtain ⟨hl,hu,hl',hu',hb,hb'⟩ := hM c z hz
    let X := (H1PassivePointV1 k × H3ModQ) × H1PassivePointV1 k
    let proj := fun w : X => w.1.1+w.2
    have hpt : Tendsto proj (𝓝 (z,0)) (𝓝 z.1) := by
      have hp : Continuous proj := by unfold proj; fun_prop
      simpa only [proj,add_zero] using hp.tendsto (z,0)
    have hzt : Tendsto (fun w : X => (proj w,w.1.2)) (𝓝 (z,0)) (𝓝 z) :=
      hpt.prodMk_nhds (continuous_snd.comp continuous_fst).continuousAt
    have hzt' : Tendsto (fun w : X => w.1.1) (𝓝 (z,0)) (𝓝 z.1) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have hP := H.modPatch_locally_constant c z.1 hz'.1
    filter_upwards [hpt.eventually ((A.open_base c).mem_nhds hz'.1),
      hpt.eventually hP, hzt'.eventually hP,
      hzt.eventually (margin_open_v5 hlo (Z.line_analytic z hz').continuousAt hl hu),
      hzt.eventually (margin_open_v5 hlo (Z.relativeSquare_analytic z hz').continuousAt hl' hu'),
      hpt.eventually (margin_open_v5 hlo (Z.baseFrame_analytic z.1 hz'.1).continuousAt hb hb')]
        with w h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2.trans h3.symm,h4.1,h4.2,h5.1,h5.2,h6⟩
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,lo/2,hi+1,hδ,by linarith,by linarith,?_⟩
  intro s hs t ht Y
  have hall (l m : Bool) (q : ℂ × ℂ) :
      ∃ (c : α) (u : H3ModQ), (s,u) ∈ H.base.rootCore c ∧
        P1P1Same l m q (Y.modPatch (A.index c)).1 (Y.modPatch (A.index c)).2 (u 0,u 1) ∧
        P c (s,u) t := by
    obtain ⟨i,u,he,hc⟩ := H.base.whole_sky s hs l m q
    obtain ⟨c,hi,hcu⟩ := H.base.rootCore_covers i (s,u) hc
    have hx := hδ' (show t-s ∈ ball (0 : H1PassivePointV1 k) δ by
      rw [mem_ball_zero_iff,← dist_eq_norm]; exact ht) c (s,u) hcu
    change P c (s,u) (s+(t-s)) at hx
    rw [add_comm,sub_add_cancel] at hx
    refine ⟨c,u,hcu,?_,hx⟩
    rw [← hi] at he
    exact (show Y.modPatch (A.index c) = _ from hx.2.1).symm ▸ he
  obtain ⟨c₀,u₀,_,_,hP⟩ := hall false false (0,0)
  have ht' := H.base.rootParent_inside c₀ hP.1
  refine ⟨ht',H.base.locally_standard t ht',?_⟩
  intro l m q
  obtain ⟨c,u,hcu,he,h⟩ := hall l m q
  have hu := (H.base.rootCore_actual c hcu).2.2
  have hu' : (![u 0,u 1] : H3ModQ) = u := by funext j; fin_cases j <;> rfl
  obtain ⟨W,hW⟩ := A.lift c t h.1
  have hdom := hW.2.2.2.2.2.1
    (show ((u 0,u 1),(1 : ℂ)) ∈ h1SymbolCone (A.V c) from ⟨hu'.symm ▸ hu,one_ne_zero⟩)
  exact ⟨c,u,hcu,h.2.1,he,h.1,hu,hdom,H.base.localGenerator_nonzero c t h.1 u hu,h.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
