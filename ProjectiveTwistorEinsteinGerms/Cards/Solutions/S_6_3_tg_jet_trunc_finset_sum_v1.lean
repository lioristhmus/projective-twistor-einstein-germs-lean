module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tg_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter

open scoped Topology

/-- Jets of a finite sum of analytic families. -/
private theorem tgJetTrunc_finset_sum (ring : T_6_jet_trunc_ring_hom) (N : ℕ) {ι : Type}
    (s : Finset ι) (h : ι → ℂ → ℂ) (ha : ∀ k ∈ s, AnalyticAt ℂ (h k) 0) :
    jetTrunc N (fun ε => ∑ k ∈ s, h k ε) = ∑ k ∈ s, jetTrunc N (h k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [(ring N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0, map_zero]
  | @insert k s hk ih =>
    have hk' : AnalyticAt ℂ (h k) 0 := ha k (Finset.mem_insert_self k s)
    have hs : ∀ j ∈ s, AnalyticAt ℂ (h j) 0 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum : AnalyticAt ℂ (fun ε => ∑ j ∈ s, h j ε) 0 := Finset.analyticAt_fun_sum s hs
    simp only [Finset.sum_insert hk]
    rw [← ih hs]
    exact (ring N (h k) (fun ε => ∑ j ∈ s, h j ε) hk' hsum).1

/-- The card `T_6_3_tg_jet_trunc_finset_sum`. -/
theorem S_6_3_tg_jet_trunc_finset_sum_v1
    (h1 : T_6_jet_trunc_ring_hom) :
    T_6_3_tg_jet_trunc_finset_sum := by
  unfold T_6_3_tg_jet_trunc_finset_sum
  intro N ι s h ha
  exact @tgJetTrunc_finset_sum h1 N ι s h ha

end ProjectiveTwistorEinsteinGerms.Cards
