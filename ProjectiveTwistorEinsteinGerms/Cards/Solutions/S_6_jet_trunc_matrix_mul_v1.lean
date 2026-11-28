module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_trunc_matrix_mul_v1.sum (hRing : T_6_jet_trunc_ring_hom)
    {ι : Type} (N : ℕ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jetTrunc N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  unfold T_6_jet_trunc_ring_hom at hRing
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using
      (hRing N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := (hRing N (f a) (fun ε => ∑ i ∈ s, f i ε)
      (hf a (Finset.mem_insert_self a s)) (s.analyticAt_fun_sum hs)).1
    simp only [Finset.sum_insert ha]
    rw [hadd, ih hs]

theorem S_6_jet_trunc_matrix_mul_v1 (hRing : T_6_jet_trunc_ring_hom) :
    T_6_jet_trunc_matrix_mul := by
  intro N d F G hF hG
  apply Matrix.ext
  intro i j
  change jetTrunc N (fun ε => ∑ k, F ε i k * G ε k j) =
    ∑ k, jetTrunc N (fun ε => F ε i k) * jetTrunc N (fun ε => G ε k j)
  rw [S_6_jet_trunc_matrix_mul_v1.sum hRing N Finset.univ
    (fun k ε => F ε i k * G ε k j) (fun k _ => (hF i k).mul (hG k j))]
  unfold T_6_jet_trunc_ring_hom at hRing
  exact Finset.sum_congr rfl fun k _ =>
    (hRing N _ _ (hF i k) (hG k j)).2.1

end ProjectiveTwistorEinsteinGerms.Cards
