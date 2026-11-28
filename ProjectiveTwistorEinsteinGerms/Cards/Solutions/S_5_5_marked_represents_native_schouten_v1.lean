module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_represents_native_schouten

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor
open CoordinateFields ActualMetricCovariantSlotCommutator MvPowerSeries Filter MarkedTrial
open scoped BigOperators Topology

theorem S_5_5_marked_represents_native_schouten_v1.Represents.germ {f g : Point → ℂ} {s : SSeries}
    (h : Represents f s) (e : g =ᶠ[𝓝 0] f) : Represents g s := by
  obtain ⟨ha, ht⟩ := h
  exact ⟨ha.congr e.symm, (taylor_germ_eq _ _ _ ha e).trans ht⟩

theorem S_5_5_marked_represents_native_schouten_v1.Represents.mul {f g : Point → ℂ} {s t : SSeries}
    (h : Represents f s) (k : Represents g t) : Represents (f*g) (s*t) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  exact ⟨hf.mul hg, taylor_mul _ _ _ _⟩

theorem S_5_5_marked_represents_native_schouten_v1.Represents.sub {f g : Point → ℂ} {s t : SSeries}
    (h : Represents f s) (k : Represents g t) : Represents (f-g) (s-t) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  exact ⟨hf.sub hg, taylor_sub _ _ _ _⟩

theorem S_5_5_marked_represents_native_schouten_v1.rep_const (c : ℂ) :
    Represents (fun _ => c) (C c) := ⟨analyticAt_const, taylor_constant c⟩

theorem S_5_5_marked_represents_native_schouten_v1.rep_sum {ι : Type} (s : Finset ι)
    (f : ι → Point → ℂ) (F : ι → SSeries)
    (h : ∀ i, Represents (f i) (F i)) : Represents (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, F i) := by
  choose ha ht using h
  refine ⟨s.analyticAt_fun_sum (fun i _ => ha i), ?_⟩
  rw [taylor_finset_sum s f ha]
  simp only [ht]

theorem S_5_5_marked_represents_native_schouten_v1.represents_nativeRic
    (g : CoordinateFields.MetricField) (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hd : (g 0).det ≠ 0) (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (a b : Index) : Represents (nativeRic g a b)
      (∑ i, FormalMetricCurvature.curvature (matrixTaylor g hg) i a b i) := by
  apply Represents.germ (rep_sum Finset.univ
    (fun i x => raisedCurvature g (ordinaryMetricInverse g) x i a b i)
    _ (fun i => ⟨ActualMetricTaylorCurvature.analytic_raised g hg hd _ _ _ _,
      ActualMetricTaylorCurvature.taylor_raised g hg hd hs _ _ _ _⟩))
  filter_upwards [determinant_eventually_ne_zero g hg hd] with x hx
  exact GaussianCoordinateRicci.ricci_eq_raisedTrace g (ordinaryMetricInverse g) x
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)) a b

theorem S_5_5_marked_represents_native_schouten_v1.represents_nativeP
    (g : CoordinateFields.MetricField) (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hd : (g 0).det ≠ 0) (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (a b : Index) :
    let M := matrixTaylor g hg
    let R := fun a b => ∑ i, FormalMetricCurvature.curvature M i a b i
    Represents (nativeP g a b) (C (1/2 : ℂ) * (R a b -
      C (1/4 : ℂ) * (∑ i, ∑ j, M⁻¹ i j * R j i) * M a b)) := by
  let inv (i j : Index) (x : Point) := (g x)⁻¹ i j
  have hI i j : Represents (inv i j) ((matrixTaylor g hg)⁻¹ i j) :=
    ⟨AnalyticMatrixInverse.analyticAt_inverse_component g hg hd i j,
      ActualMetricTaylorCurvature.taylor_inverse_entry g hg hd i j⟩
  have hr := represents_nativeRic g hg hd hs
  have tr := rep_sum Finset.univ _ _ (fun i => rep_sum Finset.univ _ _ (fun j =>
    Represents.mul (hI i j) (hr j i)))
  apply Represents.germ (Represents.mul (rep_const (1/2)) (Represents.sub (hr a b)
    (Represents.mul (Represents.mul (rep_const (1/4)) tr)
    (show Represents (fun x => g x a b) (matrixTaylor g hg a b) from ⟨hg a b,rfl⟩))))
  filter_upwards [hs] with x hx
  have sym : (g x).transpose = g x := Matrix.ext fun i j => hx j i
  have hi : ((g x)⁻¹).transpose = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, sym]
  have sw : (∑ i, ∑ j, inv i j x * nativeRic g i j x) = ∑ i, ∑ j, inv i j x * nativeRic g j i x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show inv j i x = inv i j x from congrArg (fun M : Matrix Index Index ℂ => M i j) hi]
  change (nativeRic g a b x - ((∑ i, ∑ j, inv i j x * nativeRic g i j x)/4)*g x a b)/2 =
    (1/2)*(nativeRic g a b x - (1/4)*(∑ i, ∑ j, inv i j x * nativeRic g j i x)*g x a b)
  rw [sw]
  ring

/-- Proof: Ricci of the actual metric is, near the origin, the raised curvature trace, whose
Taylor series is the formal curvature of the Taylor matrix; Taylor series respect products,
differences, constants, finite sums and the inverse matrix, and symmetry swaps the trace. -/
theorem S_5_5_marked_represents_native_schouten_v1 : T_5_5_marked_represents_native_schouten := by
  unfold T_5_5_marked_represents_native_schouten
  exact S_5_5_marked_represents_native_schouten_v1.represents_nativeP

end ProjectiveTwistorEinsteinGerms.Cards
