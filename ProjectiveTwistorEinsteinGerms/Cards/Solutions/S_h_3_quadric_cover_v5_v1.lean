module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quadric_cover_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Matrix Topology

private def qcRead (γ : P1P1Chart) (z : F1QuadricPt) : H3ModQ :=
  (h1FrameConePointV1 (γ,false) z).1

private lemma qc_reading (γ : P1P1Chart) (z : F1QuadricPt) :
    (qcRead γ z 0,qcRead γ z 1) =
      ((f1SkyConeChartCoord γ z).1,(f1SkyConeChartCoord γ z).2.1) := by
  simp [qcRead, h1FrameConePointV1]

private lemma qc_ext {x y : H3ModQ} (h : (x 0,x 1) = (y 0,y 1)) : x = y := by
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma qc_read_continuous (γ : P1P1Chart) (z : F1QuadricPt)
    (hz : f1SkyConeSlot γ z ≠ 0) : ContinuousAt (qcRead γ) z := by
  apply continuousAt_pi.2
  intro k
  rcases γ with ⟨_ | _, _ | _⟩ <;> fin_cases k <;>
    simp [qcRead, h1FrameConePointV1, f1SkyConeChartCoord, f1SkyConeSlot] at hz ⊢ <;>
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hz

private lemma qc_open (γ : P1P1Chart) {V : Set H3ModQ} (h : IsOpen V) :
    IsOpen {z | f1SkyConeSlot γ z ≠ 0 ∧ qcRead γ z ∈ V} := by
  have hs : Continuous (f1SkyConeSlot γ) := by
    rcases γ with ⟨_ | _, _ | _⟩ <;> unfold f1SkyConeSlot <;> fun_prop
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz, hv⟩
  exact inter_mem (hs.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz))
    ((qc_read_continuous γ z hz).preimage_mem_nhds (h.mem_nhds hv))

private def qcLift (γ : P1P1Chart) (p : H3ModQ × ℂ) : F1QuadricPt :=
  f1SkyConeChartInv γ (p.1 0,p.1 1,p.2)

private lemma qc_lift_continuous (γ : P1P1Chart) : Continuous (qcLift γ) := by
  rcases γ with ⟨_ | _, _ | _⟩ <;> unfold qcLift <;> simp only [f1SkyConeChartInv] <;> fun_prop

/-- The fibre is the full group of complex units. -/
private lemma qc_connected (F : T_f_3_fixed_quantization_and_sky_points_v1)
    (γ : P1P1Chart) {V : Set H3ModQ} (hp : IsPreconnected V) (hn : V.Nonempty) :
    IsConnected (f1SkyConeSet ∩ {z | f1SkyConeSlot γ z ≠ 0 ∧ qcRead γ z ∈ V}) := by
  have A := F.2.2.2.2.2.1
  have he : f1SkyConeSet ∩ {z | f1SkyConeSlot γ z ≠ 0 ∧ qcRead γ z ∈ V} =
      qcLift γ '' (V ×ˢ ({0}ᶜ : Set ℂ)) := by
    ext z
    constructor
    · rintro ⟨hz, hs, hv⟩
      obtain ⟨ht,hi⟩ := A.2.1 γ z ⟨hz,hs⟩
      refine ⟨(qcRead γ z,(f1SkyConeChartCoord γ z).2.2), ⟨hv,ht⟩, ?_⟩
      have h := qc_reading γ z
      have h0 : qcRead γ z 0 = (f1SkyConeChartCoord γ z).1 := congrArg (fun p : ℂ × ℂ => p.1) h
      have h1 : qcRead γ z 1 = (f1SkyConeChartCoord γ z).2.1 := congrArg (fun p : ℂ × ℂ => p.2) h
      change f1SkyConeChartInv γ (qcRead γ z 0,qcRead γ z 1,(f1SkyConeChartCoord γ z).2.2) = z
      rw [h0,h1]
      exact hi
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
      obtain ⟨hz,hi⟩ := A.2.2.1 γ (u 0,u 1,t) ht
      have hr : qcRead γ (qcLift γ (u,t)) = u := by
        apply qc_ext
        rw [qc_reading]
        simp only [qcLift, hi]
      exact ⟨hz.1,hz.2,hr.symm ▸ hu⟩
  rw [he]
  have hc : IsConnected ({0}ᶜ : Set ℂ) := Complex.range_exp ▸ isConnected_range Complex.continuous_exp
  exact (show IsConnected (V ×ˢ ({0}ᶜ : Set ℂ)) from
    ⟨hn.prod hc.1,hp.prod hc.2⟩).image _ (qc_lift_continuous γ).continuousOn

/-- Evaluate the second pivot on the inverse of the first chart.
Nonvanishing tests whether each inverted angular coordinate is nonzero. -/
private lemma qc_pivot (F : T_f_3_fixed_quantization_and_sky_points_v1)
    (γ δ : P1P1Chart) (z : F1QuadricPt) (hz : z ∈ f1SkyConeChartDom γ) :
    f1SkyConeSlot δ z ≠ 0 ↔
      (γ.1 ≠ δ.1 → qcRead γ z 0 ≠ 0) ∧ (γ.2 ≠ δ.2 → qcRead γ z 1 ≠ 0) := by
  have hi : ∀ w : ℂ × ℂ × ℂ, f1SkyConeSlot δ (f1SkyConeChartInv γ w) =
      (if γ.1 = δ.1 then 1 else w.1) * (if γ.2 = δ.2 then 1 else w.2.1) * w.2.2 := by
    intro w
    rcases γ with ⟨_ | _, _ | _⟩ <;> rcases δ with ⟨_ | _, _ | _⟩ <;>
      simp [f1SkyConeSlot, f1SkyConeChartInv]
  obtain ⟨ht,hback⟩ := F.2.2.2.2.2.1.2.1 γ z hz
  have e := hi (f1SkyConeChartCoord γ z)
  rw [hback] at e
  rw [e]
  by_cases h : γ.1 = δ.1 <;> by_cases k : γ.2 = δ.2 <;>
    simp [h,k,ht,qcRead,h1FrameConePointV1]

private lemma qc_transition (F : T_f_3_fixed_quantization_and_sky_points_v1)
    (γ δ : P1P1Chart) (z : F1QuadricPt) (hz : z ∈ f1SkyConeChartDom γ)
    (hw : z ∈ f1SkyConeChartDom δ) :
    p1p1Coord γ δ (qcRead γ z 0,qcRead γ z 1) = (qcRead δ z 0,qcRead δ z 1) := by
  rw [qc_reading, qc_reading, F.2.2.2.2.2.1.2.2.2.1 γ δ z ⟨hz,hw⟩]
  rfl

private lemma qc_factor (a b : Bool) (x y : ℂ) :
    P1Same a x b y ↔ (a ≠ b → x ≠ 0) ∧ p1FactorCoord a b x = y := by
  by_cases h : a = b
  · simp [P1Same, p1FactorCoord, h]
  · simp [P1Same, p1FactorCoord, h, eq_comm]

/-- Restrict the four F.3 charts by the angular cover, retaining the
nonzero scale in the inverse chart and reading both factors on overlaps. -/
theorem S_h_3_quadric_cover_v5_v1 (F : T_f_3_fixed_quantization_and_sky_points_v1) :
    T_h_3_quadric_cover_v5 := by
  intro α σ V hV hcov
  let Z := fun i => {z | f1SkyConeSlot (σ i) z ≠ 0 ∧ qcRead (σ i) z ∈ V i}
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hc := qc_connected F (σ i) (hV i).2.1 (hV i).2.2
    exact ⟨qc_open (σ i) (hV i).1, hc.1, hc.2⟩
  · intro z hz
    obtain ⟨γ,hγ⟩ := F.2.2.2.2.2.1.1 z hz
    obtain ⟨i,u,hu,h⟩ := hcov γ (qcRead γ z 0,qcRead γ z 1)
    obtain ⟨h₀,e₀⟩ := (qc_factor _ _ _ _).mp h.1
    obtain ⟨h₁,e₁⟩ := (qc_factor _ _ _ _).mp h.2
    have hs := (qc_pivot F γ (σ i) z hγ).mpr ⟨h₀,h₁⟩
    have he : qcRead (σ i) z = u := qc_ext
      ((qc_transition F γ (σ i) z hγ ⟨hz,hs⟩).symm.trans (Prod.ext e₀ e₁))
    exact ⟨i,hz,hs,he.symm ▸ hu⟩
  · exact fun i z hz => (qc_read_continuous (σ i) z hz.2.1).continuousWithinAt
  · exact fun _ _ hz => ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
  · intro i j z hz
    have hi : z ∈ f1SkyConeChartDom (σ i) := ⟨hz.1.1,hz.1.2.1⟩
    have hj : z ∈ f1SkyConeChartDom (σ j) := ⟨hz.2.1,hz.2.2.1⟩
    have hn := (qc_pivot F (σ i) (σ j) z hi).mp hj.2
    have e := qc_transition F (σ i) (σ j) z hi hj
    exact ⟨⟨(qc_factor _ _ _ _).mpr ⟨hn.1,congrArg Prod.fst e⟩,
      (qc_factor _ _ _ _).mpr ⟨hn.2,congrArg Prod.snd e⟩⟩,
      qc_ext e⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
