module

public import ProjectiveTwistorEinsteinGerms.Curvature.IndefiniteMetricFrame

/-!
# An actual open domain and analyticity of the constructed metric frame

Only the original metric entries are assumed analytic. All frame functions
are the explicit four-stage construction. The domain is an actual open
neighborhood at each flat-background point, not an extra existence witness.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticMetricFrame

open FixedTangent PlaneWaves LorentzWavePair MetricFrameOperations IndefiniteMetricFrame
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analyticAt_stages {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hD : Admissible (M u)) :
    (∀ a, AnalyticAt ℂ (fun z => e0 (M z) a) u) ∧
    (∀ a, AnalyticAt ℂ (fun z => pre1 (M z) a) u) ∧
    (∀ a, AnalyticAt ℂ (fun z => e1 (M z) a) u) ∧
    (∀ a, AnalyticAt ℂ (fun z => pre2 (M z) a) u) ∧
    (∀ a, AnalyticAt ℂ (fun z => e2 (M z) a) u) ∧
    (∀ a, AnalyticAt ℂ (fun z => pre3 (M z) a) u) ∧
    (∀ a, AnalyticAt ℂ (fun z => e3 (M z) a) u) := by
  have h0 a : AnalyticAt ℂ (fun z => e0 (M z) a) u :=
    analyticAt_normalize_component (M := M) (s := fun _ : E => 1)
      (v := fun _ => PhysicalFrame.frame 0) hM analyticAt_const (fun _ => analyticAt_const) (hD 0) a
  have hp1 a : AnalyticAt ℂ (fun z => pre1 (M z) a) u :=
    analyticAt_remove_component (M := M) (s := fun _ : E => 1)
      (v := fun _ => PhysicalFrame.frame 1) (w := fun z => e0 (M z))
      hM analyticAt_const (fun _ => analyticAt_const) h0 a
  have h1 a : AnalyticAt ℂ (fun z => e1 (M z) a) u :=
    analyticAt_normalize_component (M := M) (s := fun _ : E => -1)
      (v := fun z => pre1 (M z)) hM analyticAt_const hp1 (hD 1) a
  have hi2 a : AnalyticAt ℂ (fun z => remove (M z) 1 (PhysicalFrame.frame 2) (e0 (M z)) a) u :=
    analyticAt_remove_component (M := M) (s := fun _ : E => 1)
      (v := fun _ => PhysicalFrame.frame 2) (w := fun z => e0 (M z))
      hM analyticAt_const (fun _ => analyticAt_const) h0 a
  have hp2 a : AnalyticAt ℂ (fun z => pre2 (M z) a) u :=
    analyticAt_remove_component (M := M) (s := fun _ : E => -1)
      (v := fun z => remove (M z) 1 (PhysicalFrame.frame 2) (e0 (M z)))
      (w := fun z => e1 (M z)) hM analyticAt_const hi2 h1 a
  have h2 a : AnalyticAt ℂ (fun z => e2 (M z) a) u :=
    analyticAt_normalize_component (M := M) (s := fun _ : E => -1)
      (v := fun z => pre2 (M z)) hM analyticAt_const hp2 (hD 2) a
  have hi3 a : AnalyticAt ℂ (fun z => remove (M z) 1 (PhysicalFrame.frame 3) (e0 (M z)) a) u :=
    analyticAt_remove_component (M := M) (s := fun _ : E => 1)
      (v := fun _ => PhysicalFrame.frame 3) (w := fun z => e0 (M z))
      hM analyticAt_const (fun _ => analyticAt_const) h0 a
  have hj3 a : AnalyticAt ℂ (fun z => remove (M z) (-1)
      (remove (M z) 1 (PhysicalFrame.frame 3) (e0 (M z))) (e1 (M z)) a) u :=
    analyticAt_remove_component (M := M) (s := fun _ : E => -1)
      (v := fun z => remove (M z) 1 (PhysicalFrame.frame 3) (e0 (M z)))
      (w := fun z => e1 (M z)) hM analyticAt_const hi3 h1 a
  have hp3 a : AnalyticAt ℂ (fun z => pre3 (M z) a) u :=
    analyticAt_remove_component (M := M) (s := fun _ : E => -1)
      (v := fun z => remove (M z) (-1) (remove (M z) 1 (PhysicalFrame.frame 3) (e0 (M z))) (e1 (M z)))
      (w := fun z => e2 (M z)) hM analyticAt_const hj3 h2 a
  have h3 a : AnalyticAt ℂ (fun z => e3 (M z) a) u :=
    analyticAt_normalize_component (M := M) (s := fun _ : E => -1)
      (v := fun z => pre3 (M z)) hM analyticAt_const hp3 (hD 3) a
  exact ⟨h0, hp1, h1, hp2, h2, hp3, h3⟩

theorem analyticAt_frameVector {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hD : Admissible (M u)) (j : Fin 4) (a : Index) :
    AnalyticAt ℂ (fun z => frameVector (M z) j a) u := by
  obtain ⟨h0, _, h1, _, h2, _, h3⟩ := analyticAt_stages hM hD
  fin_cases j
  · exact h0 a
  · exact h1 a
  · exact h2 a
  · exact h3 a

theorem analyticAt_scalar {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hD : Admissible (M u)) (j : Fin 4) :
    AnalyticAt ℂ (fun z => scalar (M z) j) u := by
  obtain ⟨_, hp1, _, hp2, _, hp3, _⟩ := analyticAt_stages hM hD
  fin_cases j
  · exact analyticAt_const.fun_mul (analyticAt_pair hM (fun _ => analyticAt_const) (fun _ => analyticAt_const))
  · exact analyticAt_const.fun_mul (analyticAt_pair hM hp1 hp1)
  · exact analyticAt_const.fun_mul (analyticAt_pair hM hp2 hp2)
  · exact analyticAt_const.fun_mul (analyticAt_pair hM hp3 hp3)

theorem eventually_admissible_of_flat {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hf : M u = FixedTangent.metric) :
    ∀ᶠ z in 𝓝 u, Admissible (M z) := by
  have hD : Admissible (M u) := by rw [hf]; exact admissible_metric
  have he (j : Fin 4) : ∀ᶠ z in 𝓝 u, scalar (M z) j ∈ AnalyticSquareRoot.domain :=
    (analyticAt_scalar hM hD j).continuousAt.eventually
      (AnalyticSquareRoot.isOpen_domain.mem_nhds (hD j))
  filter_upwards [he 0, he 1, he 2, he 3] with z h0 h1 h2 h3
  intro j
  fin_cases j <;> assumption

omit [NormedSpace ℂ E] in
def domain (M : E → Matrix Index Index ℂ) : Set E := interior {z | Admissible (M z)}

omit [NormedSpace ℂ E] in
theorem isOpen_domain (M : E → Matrix Index Index ℂ) : IsOpen (domain M) := isOpen_interior

theorem mem_domain_of_flat {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hf : M u = FixedTangent.metric) :
    u ∈ domain M := mem_interior_iff_mem_nhds.mpr (eventually_admissible_of_flat hM hf)

omit [NormedSpace ℂ E] in
theorem admissible_of_mem_domain {M : E → Matrix Index Index ℂ} {u : E} (hu : u ∈ domain M) :
    Admissible (M u) := interior_subset hu

theorem analyticAt_frame {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hu : u ∈ domain M) (j : Fin 4) (a : Index) :
    AnalyticAt ℂ (fun z => frameVector (M z) j a) u :=
  analyticAt_frameVector hM (admissible_of_mem_domain hu) j a

omit [NormedSpace ℂ E] in
theorem frame_gram {M : E → Matrix Index Index ℂ} {u : E} (hu : u ∈ domain M)
    (hM : ∀ a b, M u a b = M u b a) (j k : Fin 4) :
    pair (M u) (frameVector (M u) j) (frameVector (M u) k) =
      if j = k then (if j = 0 then 1 else -1) else 0 :=
  IndefiniteMetricFrame.frame_gram (M u) (admissible_of_mem_domain hu) hM j k

omit [NormedSpace ℂ E] in
theorem frame_fixed {M : E → Matrix Index Index ℂ} {u : E} (hu : u ∈ domain M)
    (hM : sigmaMatrix (M u) = M u) (j : Fin 4) :
    sigma (frameVector (M u) j) = frameVector (M u) j :=
  IndefiniteMetricFrame.frame_fixed (M u) (admissible_of_mem_domain hu) hM j

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem frame_at_flat {M : E → Matrix Index Index ℂ} {u : E}
    (hf : M u = FixedTangent.metric) (j : Fin 4) : frameVector (M u) j = PhysicalFrame.frame j := by
  rw [hf, frameVector_metric]

end ProjectiveTwistorEinsteinGerms.AnalyticMetricFrame
