module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_read_germ
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- The finite readout `F.X = jetTrunc Y` as a germ at every core point. -/
private theorem launchFiniteReadGerm {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {F : FiniteGenerationNormalization k} (hF : IsLaunchFiniteSourceNormalization P a E F)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ F.nearby) (dom : HasCommonSkyBuffer (F.domain N p))
    (Y : ℂ → StoredRayTuple ℂ)
    (readF : ∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x))
    (s : StoredRayComponent) (x : StoredRayArgument s) (hx : x ∈ StoredSkyCore s) :
    F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => Y ε s y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ranges⟩ := dom
  have hj := hF.2.1 N s
  have hm := (hj.2.2 (p,x) (hj.2.1 ⟨hp,hx⟩)).2
  filter_upwards [(ranges s).2.1.mem_nhds hm] with y hy
  exact readF s y hy

/-- The card `T_6_3_launch_finite_read_germ`. -/
theorem S_6_3_launch_finite_read_germ_v1 :
    T_6_3_launch_finite_read_germ := by
  unfold T_6_3_launch_finite_read_germ
  intro k P a E F hF N p hp dom Y readF s x hx
  exact @launchFiniteReadGerm k P a E F hF N p hp dom Y readF s x hx

end ProjectiveTwistorEinsteinGerms.Cards
