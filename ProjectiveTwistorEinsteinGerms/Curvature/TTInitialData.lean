module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedRealWaves

/-!
# Actual spatial initial hypersurface and normalized TT Cauchy data

The three real coordinates are embedded in the original Hermitian tangent
space using the already constructed physical spatial frame. Spatial
derivatives below are actual real derivatives on that hypersurface.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TTInitialData

open FixedTangent PlaneWaves PhysicalFrame PhysicalTT RealTT TimeGauge LorentzWavePair
open FiniteMoments NormalizedProfiles NormalizedRealWaves ComplexConjugate
open scoped BigOperators

def spatialPoint (y : Fin 3 → ℝ) : Point := fun a => ∑ i, (y i : ℂ) * frame i.succ a

theorem spatialPoint_sigma (y : Fin 3 → ℝ) : sigma (spatialPoint y) = spatialPoint y := by
  funext a
  simp only [sigma, spatialPoint, map_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  rw [show conj (frame i.succ a.swap) = frame i.succ a from congrFun (frame_sigma i.succ) a]

theorem analyticAt_spatialPoint (y : Fin 3 → ℝ) : AnalyticAt ℝ spatialPoint y := by
  apply AnalyticAt.pi
  intro a
  apply Finset.analyticAt_fun_sum
  intro i _
  have hi : AnalyticAt ℝ (fun u : Fin 3 → ℝ => (u i : ℂ)) y :=
    (Complex.ofRealCLM.analyticAt (y i)).comp (f := fun u : Fin 3 → ℝ => u i)
      ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt y)
  exact hi.mul analyticAt_const

def spatialShift (y : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  fun j => y j + if j = i then t else 0

theorem spatialPoint_shift (y : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    spatialPoint (spatialShift y i t) = frameShift (spatialPoint y) i.succ (t : ℂ) := by
  funext a
  change (∑ j : Fin 3, ((y j + if j = i then t else 0 : ℝ) : ℂ) * frame j.succ a) =
    (∑ j : Fin 3, (y j : ℂ) * frame j.succ a) + (t : ℂ) * frame i.succ a
  have he (j : Fin 3) : ((y j + if j = i then t else 0 : ℝ) : ℂ) * frame j.succ a =
      (y j : ℂ) * frame j.succ a + if j = i then (t : ℂ) * frame j.succ a else 0 := by
    by_cases h : j = i <;> simp [h, add_mul]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

def spatialPartial (i : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (y : Fin 3 → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (spatialShift y i t)) 0

theorem spatialPartial_pullback (i : Fin 3) (f : Point → ℂ) (y : Fin 3 → ℝ) :
    spatialPartial i (fun z => f (spatialPoint z)) y = framePartial i.succ f (spatialPoint y) := by
  simp only [spatialPartial, framePartial, spatialPoint_shift]

theorem divergence_pullback (F : Point → Fin 3 → Fin 3 → ℂ)
    (hF : ∀ x j, (∑ i : Fin 3, framePartial i.succ (fun z => F z i j) x) = 0)
    (y : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 3, spatialPartial i (fun u => F (spatialPoint u) i j) y) = 0 := by
  calc
    _ = ∑ i : Fin 3, framePartial i.succ (fun z => F z i j) (spatialPoint y) := by
      apply Finset.sum_congr rfl
      intro i _
      exact spatialPartial_pullback i (fun z => F z i j) y
    _ = 0 := hF (spatialPoint y) j

def initialA (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℂ :=
  frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
    (nullCovector z) (gaugedPolarization z) (spatialPoint y) i.succ j.succ

def initialB (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℂ :=
  (1 / 2 : ℂ) * framePartial 0 (fun x => frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
    (nullCovector z) (gaugedPolarization z) x i.succ j.succ) (spatialPoint y)

theorem initialB_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    initialB N r c z y i j =
      frameSum (fun l => timeAmplitude (sourceAmplitude N r c 1 l) (sourceFrequency N l) (nullCovector z))
        (sourceFrequency N) (nullCovector z) (gaugedPolarization z) (spatialPoint y) i.succ j.succ :=
  frameSum_time_data _ _ _ _ _ _ _

theorem initialA_TT (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) :
    (∑ i : Fin 3, initialA N r c z y i i) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, spatialPartial i (fun u => initialA N r c z u i j) y) = 0) := by
  refine ⟨(normalized_gauged_TT N r c z (spatialPoint y)).1, ?_⟩
  intro j
  exact divergence_pullback
    (fun x i j => frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
      (nullCovector z) (gaugedPolarization z) x i.succ j.succ)
    (fun x j => (normalized_gauged_TT N r c z x).2 j) y j

theorem initialB_TT (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) :
    (∑ i : Fin 3, initialB N r c z y i i) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, spatialPartial i (fun u => initialB N r c z u i j) y) = 0) := by
  refine ⟨(normalized_gauged_time_TT N r c z (spatialPoint y)).1, ?_⟩
  intro j
  exact divergence_pullback
    (fun x i j => (1 / 2 : ℂ) * framePartial 0
      (fun u => frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
        (nullCovector z) (gaugedPolarization z) u i.succ j.succ) x)
    (fun x j => (normalized_gauged_time_TT N r c z x).2 j) y j

theorem initialA_reality (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    conj (initialA N r c z y i j) = initialA N r c z y i j :=
  frameSum_reality _ _ _ _ _ (spatialPoint_sigma y) _ _

theorem initialB_reality (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    conj (initialB N r c z y i j) = initialB N r c z y i j := by
  rw [initialB_eq]
  exact frameSum_reality _ _ _ _ _ (spatialPoint_sigma y) _ _

theorem analyticAt_initialA (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    AnalyticAt ℝ (fun u => initialA N r c z u i j) y :=
  (analyticAt_frameSum _ _ _ _ (spatialPoint y) i.succ j.succ).comp (analyticAt_spatialPoint y)

theorem analyticAt_initialB (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    AnalyticAt ℝ (fun u => initialB N r c z u i j) y := by
  simp_rw [initialB_eq]
  exact (analyticAt_frameSum _ _ _ _ (spatialPoint y) i.succ j.succ).comp (analyticAt_spatialPoint y)

end ProjectiveTwistorEinsteinGerms.TTInitialData
