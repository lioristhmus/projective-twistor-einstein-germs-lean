module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_source_sky_overlap
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

private theorem source_factor_rechart (a b : Bool) (z w : ℂ) (h : P1Same a z b w) :
    ∃ H : ℂ → ℂ, H z = w ∧ DifferentiableAt ℂ H z ∧ ∀ᶠ u in 𝓝 z, P1Same a u b (H u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hab,hz,rfl⟩
  · exact ⟨id,rfl,differentiableAt_id,Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨fun u => u⁻¹,rfl,differentiableAt_inv (𝕜 := ℂ) hz,?_⟩
    filter_upwards [continuousAt_id.eventually_ne hz] with u hu
    exact Or.inr ⟨hab,hu,rfl⟩

theorem S_4_3_source_sky_overlap_v1 : T_4_3_source_sky_overlap := by
  intro ι U O φ α c Q hinc a b a' b' z z' hsame
  have hsky := hinc.2.2.2
  have hp := hsky.self_of_nhds.2.1.1 a b z a' b' z' hsame
  obtain ⟨L,hL,dL,eL⟩ := source_factor_rechart a a' z.1 z'.1 hp.1
  obtain ⟨M,hM,dM,eM⟩ := source_factor_rechart b b' z.2 z'.2 hp.2
  let H := fun u : ℂ × ℂ => (L u.1,M u.2)
  have dh : DifferentiableAt ℂ H z :=
    (dL.comp z differentiableAt_fst).prodMk (dM.comp z differentiableAt_snd)
  refine ⟨H,Prod.ext hL hM,dh,?_⟩
  have hb := continuous_fst.continuousAt (x := ((0 : MPt),z))
  have hs := continuous_snd.continuousAt (x := ((0 : MPt),z))
  filter_upwards [hb.tendsto.eventually hsky,
    ((continuous_fst.continuousAt (x := z)).comp hs).tendsto.eventually eL,
    ((continuous_snd.continuousAt (x := z)).comp hs).tendsto.eventually eM] with u hu hl hm
  have hx : P1P1Same a b u.2 a' b' (H u.2) := ⟨hl,hm⟩
  exact ⟨hx,hu.1 a b u.2 a' b' _ hx⟩

end ProjectiveTwistorEinsteinGerms.Cards

