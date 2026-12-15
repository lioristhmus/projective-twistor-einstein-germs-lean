module

-- Adapted from the registered E.2 convex_quotient_family proof, for germ involutivity.

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_integrable_separated_quotient_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_integrable_initialized_flow_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_uniform_convex_graphs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_buffered_quotient_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped BigOperators Matrix Topology

private theorem restrict_parameter {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {V : Set P} {D : Set X} {f : P × X → Y}
    (hf : AnalyticOnNhd ℂ f (V ×ˢ D)) {b : P} (hb : b ∈ V) :
    AnalyticOnNhd ℂ (fun x => f (b,x)) D :=
  fun x hx => (hf (b,x) ⟨hb,hx⟩).comp (f := fun w : X => (b,w)) (x := x)
    (analyticAt_const.prod analyticAt_id)

private theorem swap_an {p : Point × ℂ} (hp : p.2 ≠ 0) :
    AnalyticAt ℂ alphaChartSwap p := by
  have h1 := (ContinuousLinearMap.fst ℂ Point ℂ).analyticAt p
  have h2 : AnalyticAt ℂ (fun q : Point × ℂ => q.2) p :=
    (ContinuousLinearMap.snd ℂ Point ℂ).analyticAt p
  exact h1.prod (h2.inv hp)

private theorem other_chart {a c : Bool} (h : a ≠ c) : c = !a := by
  cases a <;> cases c <;> first | rfl | exact (h rfl).elim

private theorem central_section (a : Bool) (ζ : ℂ) :
    alphaSection a ![0,0,ζ] = (0,ζ) := by
  apply Prod.ext
  · cases a <;> ext ⟨i,j⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [alphaSection,alphaMkPoint]
  · cases a <;> rfl

set_option maxHeartbeats 900000 in
/-- Use the initialized family to choose one radius and form all quotients.
The moving graph condition is checked by fixing a free-coordinate value
at the limit and using the uniform angular margin along the sequence. -/
theorem S_e_2_integrable_separated_quotient_v5_v1
    (hInit : T_e_2_integrable_initialized_flow_v5)
    (hConv : T_e_2_uniform_convex_graphs_v1)
    (hQuot : T_e_2_buffered_quotient_v1) (frame : T_4_1_family_radial_frame) :
    T_e_2_integrable_separated_quotient_v5 := by
  intro P _ _ _ W K g hW hK hne hKW Charts
  have supplied : ∀ (ρ : ℝ) (E : P → Point → Matrix Index Index ℂ),
    (∀ p ∈ W,
      (0 < ρ ∧ ∀ x ∈ ball (0 : Point) ρ, (g p x).det ≠ 0) ∧
      IsRadialFrameOn (g p) ρ (E p) ∧
      ∀ a : Bool, ∀ᶠ z : Point × ℂ in 𝓝 ((0 : Point),(0 : ℂ)),
        let X := alphaFieldNorm (g p) (E p) a
        ∃ c d : ℂ, VectorField.lieBracket ℂ (X 0) (X 1) z =
          c • X 0 z + d • X 1 z) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => g q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : P × Point => E q.1 q.2 i j) (W ×ˢ ball (0 : Point) ρ)) →
    Charts ρ E := by
    intro ρ E hData hg hE
    obtain ⟨V₀,R,s,t,Ψ,H,Γ,hV₀,hKV₀,hV₀W,ht,h4,hsR,hR,hdefH,hdefΓ,hAn,hΨ,hH,hΓ,hField,hF⟩ :=
      hInit P W K g ρ E hW hK hne hKW hData hg hE
    have hSec := fun b hb a => (hF b hb a).2.2.2.2.2.2
    obtain ⟨V,r,M,hV,hKV,hVV,hRpos,hM,h2,hMr,hDrift,hB⟩ :=
      hConv P V₀ K s t H Γ hV₀ hK hKV₀ ht h4 hH hΓ
        (fun b hb a ζ hζ => ((hF b hb a).2.2.2.1 ζ hζ).1)
        (fun b hb a z h0 h1 h2 =>
          ⟨(hSec b hb a z h0 h1 h2).1,fun y hy => ((hSec b hb a z h0 h1 h2).2.2 y hy).1⟩)
    have hVW := hVV.trans hV₀W
    let U := fun b => e2BufferedUV1 r M (Γ b)
    let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
    let φ := fun b => e2BufferedPhiV1 (H b)
    have hq (b : P) (hb : b ∈ V) :=
      hQuot (g b) (E b) R s t r M (Ψ b) (H b) (Γ b) ht h4 hsR hRpos hM h2 hMr hDrift
        (fun x hx => ((hData b (hVW hb)).2.1.2 x (ball_subset_ball hR hx)).2.1)
        (fun a p hp hζ => (hField b (hVV hb) a p hp hζ).1)
        (hdefΓ b)
        (fun a => restrict_parameter (hΨ a) (hVV hb))
        (fun a => restrict_parameter (hH a) (hVV hb))
        (fun a => restrict_parameter (hΓ a) (hVV hb))
        (fun a => by
          obtain ⟨h0,h1,h2',h3,_,h5,h6⟩ := hF b (hVV hb) a
          exact ⟨h0,h1,h2',h3,h5,h6⟩)
        (hB b hb)
    have hQ := fun b hb => (hq b hb).1
    have hOvl := fun b hb => (hq b hb).2
    let DU := fun a => {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ U q.1 a}
    let DO := fun a c => {q : P × (Fin 3 → ℂ) | q.1 ∈ V ∧ q.2 ∈ O q.1 a c}
    let graph := fun (a : Bool) (y : Fin 2 → ℂ) (q : P × (Fin 3 → ℂ)) => Γ q.1 a y q.2
    let hit := fun (a : Bool) (y : Fin 2 → ℂ) (q : P × (Fin 3 → ℂ)) =>
      H q.1 (!a) (alphaChartSwap (graph a y q))
    have hgraph (a : Bool) (y : Fin 2 → ℂ) (hy : y ∈ ball (0 : Fin 2 → ℂ) (2*r))
        (q : P × (Fin 3 → ℂ)) (hqU : q ∈ DU a) : AnalyticAt ℂ (graph a y) q := by
      have h0 := hqU.2
      have hproj : AnalyticAt ℂ (fun v : P × (Fin 3 → ℂ) => (v.1,y,v.2)) q :=
        ((ContinuousLinearMap.fst ℂ P (Fin 3 → ℂ)).analyticAt q).prod
          (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ)).analyticAt q))
      exact (hΓ a (q.1,y,q.2) ⟨hVV hqU.1, ball_subset_ball (by linarith) hy,
        by linarith [h0.1],by linarith [h0.2.1],by linarith [h0.2.2.1]⟩).comp
        (f := fun v : P × (Fin 3 → ℂ) => (v.1,y,v.2)) (x := q) hproj
    have hgen (a : Bool) (y : Fin 2 → ℂ) (hy : y ∈ ball (0 : Fin 2 → ℂ) (2*r))
        (q : P × (Fin 3 → ℂ)) (hu : q ∈ DU a) (hn : (graph a y q).2 ≠ 0)
        (hi : (graph a y q).2⁻¹ ∈ ball (0 : ℂ) 2) : AnalyticAt ℂ (hit a y) q := by
      have hx := (((hB q.1 hu.1 a).2 q.2 hu.2.1 hu.2.2.1 hu.2.2.2.1).1 y hy).1
      have hj : AnalyticAt ℂ (fun v : P × (Fin 3 → ℂ) => (v.1,alphaChartSwap (graph a y v))) q :=
        ((ContinuousLinearMap.fst ℂ P (Fin 3 → ℂ)).analyticAt q).prod
          ((swap_an hn).comp (f := graph a y) (x := q) (hgraph a y hy q hu))
      exact (hH (!a) (q.1,alphaChartSwap (graph a y q)) ⟨hVV hu.1,
        ball_subset_ball (by linarith) hx,ball_subset_ball (by norm_num) hi⟩).comp
        (f := fun v : P × (Fin 3 → ℂ) => (v.1,alphaChartSwap (graph a y v))) (x := q) hj
    have hsize (a : Bool) (y : Fin 2 → ℂ) (hy : y ∈ ball (0 : Fin 2 → ℂ) (2*r))
        (q : P × (Fin 3 → ℂ)) (hu : q ∈ DU a) :
        ContinuousAt (fun v => ‖(WithLp.toLp 2 (graph a y v).1 : EuclideanSpace ℂ Index)‖) q :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).continuousAt.comp
        (continuous_fst.continuousAt.comp (hgraph a y hy q hu).continuousAt)).norm
    have hU (a : Bool) : IsOpen (DU a) := by
      rw [isOpen_iff_mem_nhds]
      intro q hu
      obtain ⟨h0,h1,hz,y,hy,hxy⟩ := hu.2
      have hbox : IsOpen {z : Fin 3 → ℂ | ‖z 0‖ < (M+1)*r ∧ ‖z 1‖ < (M+1)*r ∧ ‖z 2‖ < 3/2} :=
        (isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const).inter
          ((isOpen_lt (continuous_apply (1 : Fin 3)).norm continuous_const).inter
            (isOpen_lt (continuous_apply (2 : Fin 3)).norm continuous_const))
      have hb := (hV.prod hbox).mem_nhds (x := q) ⟨hu.1,h0,h1,hz⟩
      have hn := hsize a y hy q hu (isOpen_Iio.mem_nhds hxy)
      filter_upwards [hb,hn] with w hw hwy
      exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,y,hy,hwy⟩
    have hOpp (a : Bool) (q : P × (Fin 3 → ℂ)) :
        q ∈ DO a (!a) ↔ q ∈ DU a ∧
          ∃ y ∈ ball (0 : Fin 2 → ℂ) (2 * r),
            ‖(WithLp.toLp 2 (graph a y q).1 : EuclideanSpace ℂ Index)‖ < r ∧
            (graph a y q).2 ≠ 0 ∧ (graph a y q).2⁻¹ ∈ ball (0 : ℂ) 2 ∧ hit a y q ∈ U q.1 (!a) := by
      have hn : a ≠ !a := by cases a <;> decide
      simp only [DO,DU,O,U,graph,hit,e2BufferedOV1,ite_eq_right hn,mem_ofPred_eq,and_assoc]
    have hOO (a : Bool) : IsOpen (DO a (!a)) := by
      rw [isOpen_iff_mem_nhds]
      intro q hqO
      obtain ⟨hu,y,hy,hxy,hn,hi,hw⟩ := (hOpp a q).mp hqO
      have hc := (hgraph a y hy q hu).continuousAt
      have hs := (swap_an hn).continuousAt.comp (f := graph a y) (x := q) hc
      have hj : ContinuousAt (fun v : P × (Fin 3 → ℂ) => (v.1,hit a y v)) q :=
        continuous_fst.continuousAt.prodMk (hgen a y hy q hu hn hi).continuousAt
      have hjq : (q.1,hit a y q) ∈ DU (!a) := ⟨hu.1,hw⟩
      filter_upwards [(hU a).mem_nhds hu,hsize a y hy q hu (isOpen_Iio.mem_nhds hxy),
        (continuous_snd.continuousAt.comp hc) (isOpen_ne.mem_nhds hn),
        (continuous_snd.continuousAt.comp hs) (isOpen_ball.mem_nhds hi),
        hj ((hU (!a)).mem_nhds hjq)] with v hv hxy' hn' hi' hw'
      exact (hOpp a v).mpr ⟨hv,y,hy,hxy',hn',hi',hw'.2⟩
    have hAP (a c : Bool) : IsOpen (DO a c) ∧
        AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 a c q.2) (DO a c) := by
      by_cases hac : a = c
      · subst c
        have he : DO a a = DU a := by simp [DO,DU,O,U,e2BufferedOV1]
        refine ⟨he.symm ▸ hU a, ?_⟩
        have he' : (fun q : P × (Fin 3 → ℂ) => φ q.1 a a q.2) = fun q => q.2 := by
          funext q; simp [φ,e2BufferedPhiV1]
        rw [he']
        exact fun q _ => (ContinuousLinearMap.snd ℂ P (Fin 3 → ℂ)).analyticAt q
      · have hca := other_chart hac
        subst c
        refine ⟨hOO a, ?_⟩
        intro q hqO
        obtain ⟨hu,y,hy,_,hn,hi,_⟩ := (hOpp a q).mp hqO
        refine (hgen a y hy q hu hn hi).congr ?_
        filter_upwards [(hOO a).mem_nhds hqO] with w hw
        exact (hOvl w.1 hw.1 a w.2 hw.2 y hy).2.2.2.symm
    refine ⟨V,R,s,t,r,M,Ψ,H,Γ,hV,hKV,hVW,ht,h4,hsR,hR,hdefH,hdefΓ,
      fun a A => ⟨((hAn a A).1.mono (prod_mono hVV Subset.rfl)),
        ((hAn a A).2.mono (prod_mono hVV Subset.rfl))⟩,
      fun a => (hΨ a).mono (prod_mono hVV Subset.rfl),
      fun a => (hH a).mono (prod_mono hVV Subset.rfl),
      fun a => (hΓ a).mono (prod_mono hVV Subset.rfl),
      hRpos,hM,h2,hMr,hDrift,?_,?_,hU,hAP,?_,?_⟩
    · intro b hb
      refine ⟨⟨by linarith,?_⟩,hQ b hb⟩
      intro a p hp hζ
      have hP := hField b (hVV hb) a p hp hζ
      exact ⟨hP.1, fun A => ⟨(hP.2.1 A).1, (hP.2.1 A).2.1⟩, hP.2.2.1⟩
    · intro b hb a ζ hζ
      have hz : ‖ζ‖ < 2 := by linarith [mem_closedBall_zero_iff.mp hζ]
      exact (hSec b (hVV hb) a ![0,0,ζ] (by simpa using ht) (by simpa using ht) hz).1.trans
        (central_section a ζ)
    · intro G hG a
      rw [isOpen_iff_mem_nhds]
      rintro q ⟨hb,c,hz,hg'⟩
      have hmem : q ∈ DO a c := ⟨hb,hz⟩
      have hc : ContinuousAt (fun w : P × (Fin 3 → ℂ) => (w.1,φ w.1 a c w.2)) q :=
        continuous_fst.continuousAt.prodMk ((hAP a c).2 q hmem).continuousAt
      filter_upwards [(hAP a c).1.mem_nhds hmem,hc ((hG c).mem_nhds hg')] with w hw hw'
      exact ⟨hw.1,c,hw.2,hw'⟩
    · intro a c b hb x hx z hz u hu hux huz
      by_cases hac : a = c
      · subst c
        have he : (fun n => φ (u n).1 a a (u n).2) = fun n => (u n).2 := by
          funext n; simp [φ,e2BufferedPhiV1]
        change Tendsto (fun n => φ (u n).1 a a (u n).2) atTop (𝓝 z) at huz
        rw [he] at huz
        have hxz : x = z := tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hux) huz
        exact ⟨by simpa [O,e2BufferedOV1,U] using hx, by simpa [φ,e2BufferedPhiV1] using hxz⟩
      · have hca := other_chart hac
        subst c
        have hu₀ : (b,x) ∈ DU a := ⟨hb,hx⟩
        obtain ⟨y,hy,hxy⟩ := hx.2.2.2
        have hlim : Tendsto (fun n => graph a y (u n)) atTop (𝓝 (graph a y (b,x))) :=
          (hgraph a y hy (b,x) hu₀).continuousAt.tendsto.comp hux
        have hbnd : ∀ᶠ n in atTop, 103 / 200 ≤ ‖(graph a y (u n)).2‖ :=
          Eventually.of_forall (fun n => (hOvl _ (hu n).1 a _ (hu n).2 y hy).1.le)
        have hl : 103 / 200 ≤ ‖(graph a y (b,x)).2‖ :=
          ge_of_tendsto (continuous_snd.continuousAt.norm.tendsto.comp hlim) hbnd
        have hn : (graph a y (b,x)).2 ≠ 0 := norm_pos_iff.mp (by linarith)
        have hi : (graph a y (b,x)).2⁻¹ ∈ ball (0 : ℂ) 2 := by
          rw [mem_ball_zero_iff,norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hn) (by norm_num)]
          linarith
        have htend : Tendsto (fun n => hit a y (u n)) atTop (𝓝 (hit a y (b,x))) :=
          (hgen a y hy _ hu₀ hn hi).continuousAt.tendsto.comp hux
        have heq : hit a y (b,x) = z := tendsto_nhds_unique
          (htend.congr (fun n => (hOvl _ (hu n).1 a _ (hu n).2 y hy).2.2.2.symm)) huz
        have hmem := (hOpp a (b,x)).mpr ⟨hu₀,y,hy,hxy,hn,hi,by rw [heq]; exact hz⟩
        exact ⟨hmem.2,(hOvl b hb a x hmem.2 y hy).2.2.2.trans heq⟩
  refine ⟨supplied, ?_⟩
  intro ρ M hρ h₀ hg hb hint
  let _ : CompleteSpace P := FiniteDimensional.complete ℂ P
  obtain ⟨δ,hδ,hδρ,build⟩ := frame ρ M hρ
  obtain ⟨F,hF,hfr⟩ := build P W (fun q => g q.1 q.2) hW hg
    (fun q hq => hb q.1 hq.1 q.2 hq.2)
  let E := fun p x => F (p,x)
  have hr (p : P) (hp : p ∈ W) : IsRadialFrameOn (g p) δ (E p) := hfr p hp (h₀ p hp)
  refine ⟨δ,E,hδ,hδρ,hr,hF,supplied δ E ?_ ?_ hF⟩
  · intro p hp
    exact ⟨⟨hδ,fun z hz => (hb p hp z (ball_subset_ball hδρ hz)).2.1⟩,
           hr p hp,hint p hp δ hδ hδρ (E p) (hr p hp)⟩
  · exact fun i j q hq => hg i j q ⟨hq.1, ball_subset_ball hδρ hq.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
