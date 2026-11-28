module

public import ProjectiveTwistorEinsteinGerms.Analysis.CartanFiniteCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanStandardExtension

open FiniteCurvature OriginalCartanTransport OriginalCartanColumnExtension
open CartanFiniteCoordinates DirectionalDerivatives OriginalActualCoefficientJacobiR1
open scoped Topology BigOperators

/-- ALL properties of the constructed native column extension, in the standard
Fin-coordinate model. No radius or original Record norm changes. -/
def StandardExtensionLaw {m : ℕ} (n : Fin 10)
    (e : (Fin (m+1) → ℂ) → RecordPolynomial →ₐ[ℂ] ℂ)
    (b : (Fin m → ℂ) → Fin m → Column)
    (a : (Fin (m+1) → ℂ) → Fin (m+1) → Column) (r : ℝ) : Prop :=
  AnalyticOnNhd ℂ a (Metric.ball 0 r) ∧
  (∀ x ∈ Metric.ball (0 : Fin (m+1) → ℂ) r,
    a (Fin.snoc (Fin.init x) 0) = Fin.snoc (b (Fin.init x)) (Pi.single n (1 : ℂ))) ∧
  (∀ x ∈ Metric.ball (0 : Fin (m+1) → ℂ) r, a x (Fin.last m) = Pi.single n (1 : ℂ)) ∧
  (∀ (i : Fin m) x, x ∈ Metric.ball (0 : Fin (m+1) → ℂ) r →
    HasDerivAt (fun z => a (Fin.snoc (Fin.init x) z) i.castSucc)
      (fun k => -(∑ l : Fin 10, e x (actualCoefficient n l k) * a x i.castSucc l)) (x (Fin.last m))) ∧
  (∀ x ∈ Metric.ball (0 : Fin (m+1) → ℂ) r, ∀ (j : Fin (m+1)) (p : RecordPolynomial),
    directional (Pi.single j (1 : ℂ)) (fun w => e w p) x =
      ∑ k : Fin 10, a x j k * e x (direction k p))

/-- Pull the actual extension back along the explicit snoc isometry.
Initial columns, literal new column, old time ODE and ALL anchors are retained
on exactly the same positive-radius ball, including the zero-dimensional start. -/
theorem extension_to_standard {m : ℕ} (n : Fin 10)
    (e : (Fin m → ℂ) × ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (b : (Fin m → ℂ) → Fin m → Column)
    (a : (Fin m → ℂ) × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (0, 0) r))
    (h : ExtensionLaw n e b (fun i : Fin m => Pi.single i (1 : ℂ)) 0 a r) :
    StandardExtensionLaw n (fun x => e ((snocIso m).symm x)) b
      (fun x => a ((snocIso m).symm x)) r := by
  have hdom (x : Fin (m+1) → ℂ) (hx : x ∈ Metric.ball 0 r) :
      (snocIso m).symm x ∈ Metric.ball (0, 0) r :=
    (snocIso_symm_mem_ball m r x).mpr hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact AnalyticAt.comp (f := fun x : Fin (m+1) → ℂ => (snocIso m).symm x)
      (g := a) (h.1 _ (hdom x hx))
      ((snocIso m).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x)
  · intro x hx
    simpa only [snocIso_symm_snoc, snocIso_symm_apply, Fin.init_snoc, Fin.snoc_last]
      using h.2.1 _ (hdom x hx)
  · intro x hx
    exact h.2.2.1 _ (hdom x hx)
  · intro i x hx
    simpa only [snocIso_symm_snoc, snocIso_symm_apply, Fin.init_snoc, Fin.snoc_last] using!
      h.2.2.2.1 i _ (hdom x hx)
  · intro x hx j p
    have hd := directional_comp_clm (snocIso m).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun y => e y p) x (Pi.single j (1 : ℂ)) (he p _ (hdom x hx))
    change directional (Pi.single j (1 : ℂ)) (fun w => e ((snocIso m).symm w) p) x =
      directional ((snocIso m).symm (Pi.single j (1 : ℂ)))
        (fun y => e y p) ((snocIso m).symm x) at hd
    rw [snocIso_symm_direction] at hd
    exact hd.trans (h.2.2.2.2 _ (hdom x hx) j p)

end ProjectiveTwistorEinsteinGerms.OriginalCartanStandardExtension
