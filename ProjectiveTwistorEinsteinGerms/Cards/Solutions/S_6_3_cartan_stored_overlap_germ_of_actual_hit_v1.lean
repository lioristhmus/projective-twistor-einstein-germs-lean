module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cartan_stored_overlap_germ_of_actual_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_overlap_germ_of_marked_seed
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Metric Set

open scoped Topology

private theorem central_overlapSeed {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (dom : HasCommonSkyBuffer D) (h : IsActualCentralStorage D Y S)
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z) : z ∈ S.2.1 i j := by
  have model {z : P9Pt} (h : CompactModelSky z) : ModelSkyIn D z :=
    ⟨h.1,h.2.1.trans_lt dom.2.1,h.2.2.trans_lt dom.2.1⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact (h.2.2.2.2.2.2 i j z ⟨model hz.1,hz.2.1,model hz.2.2⟩).1

/-- The existing Cartan normalization puts the fixed overlap seed in the
actual normalized chart at every retained amplitude. -/
private theorem cartanStoredOverlapSeeds {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hB : IsLaunchAnalyticNormalization P a W B) (p : GenerationParam k) (hp : p ∈ B.nearby) :
    HasMarkedOverlapSeeds (B.ray p) := by
  obtain ⟨_,dom,hTc,_,_,_,_,_,normalize⟩ := hB
  intro i j z hz
  have near : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 B.Tc :=
    closedBall_mem_nhds _ (zero_lt_one.trans hTc)
  exact near.mono fun ε hε => central_overlapSeed dom
    (normalize p hp ε hε).2.2.2.2.2.2.1 i j z hz

/-- No further normalized overlap field is needed on the Cartan side.
The given actual physical hit germ is read from the same Cartan witness. -/
private theorem cartanStoredOverlapGerm_of_actualHit (storedOverlapGerm_of_markedSeed : T_6_3_stored_overlap_germ_of_marked_seed) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hB : IsLaunchAnalyticNormalization P a W B) (p : GenerationParam k) (hp : p ∈ B.nearby)
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z) :
    let target := fun u : ℂ × P9Pt => (W.ray p u.1).2.2.1 i j (storedMoser (B.Y p u.1) i false u.2)
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), storedMoser (B.Y p u.1) i false u.2 ∈ (W.ray p u.1).2.1 i j) →
    target (0,z) = generationFlatToPhysical (k5Transition i j z) → AnalyticAt ℂ target (0,z) →
    ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      u.2 ∈ (B.ray p u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap B.D (B.Y p u.1) (W.ray p u.1) i j := by
  have seed := cartanStoredOverlapSeeds hB p hp i j z hz
  obtain ⟨_,dom,hTc,_,_,reg,_,_,normalize⟩ := hB
  have pos : 0 < B.Tc := zero_lt_one.trans hTc
  have center := (normalize p hp 0 (mem_closedBall_self pos.le)).2.2.2.2.2.2.1
  have near : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 B.Tc := closedBall_mem_nhds _ pos
  have laws := near.mono fun ε hε =>
    let h := normalize p hp ε hε
    And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.2.1)
  exact storedOverlapGerm_of_markedSeed B.nearby p hp B.Tc pos.le P B.D B.Y
    (W.ray p) (B.ray p) dom reg center laws i j z hz seed

/-- The card `T_6_3_cartan_stored_overlap_germ_of_actual_hit`. -/
theorem S_6_3_cartan_stored_overlap_germ_of_actual_hit_v1
    (h1 : T_6_3_stored_overlap_germ_of_marked_seed) :
    T_6_3_cartan_stored_overlap_germ_of_actual_hit := by
  unfold T_6_3_cartan_stored_overlap_germ_of_actual_hit
  intro k P a W B hB p hp i j z hz
  exact @cartanStoredOverlapGerm_of_actualHit h1 k P a W B hB p hp i j z hz

end ProjectiveTwistorEinsteinGerms.Cards
