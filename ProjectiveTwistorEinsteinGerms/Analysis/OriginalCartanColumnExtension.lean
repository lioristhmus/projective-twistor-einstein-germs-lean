module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanNativePrimitives

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanColumnExtension

open FiniteCurvature OriginalCartanTransport OriginalCartanJointAnchor
open OriginalCartanNativePrimitives DirectionalDerivatives
open OriginalActualCoefficientJacobiR1 Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def extendedDirections {m : ℕ} (v : Fin m → E) : Fin (m+1) → E × ℂ :=
  Fin.snoc (fun i => (v i, (0 : ℂ))) ((0 : E), (1 : ℂ))

omit [NormedSpace ℂ E] in
theorem ball_projections (q₀ : E) (r : ℝ) (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) : y.1 ∈ Metric.ball q₀ r ∧ ‖y.2‖ < r := by
  have hn : ‖y - (q₀, 0)‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  constructor
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_fst_le (y - (q₀, 0))).trans_lt hn
  · simpa only [Prod.snd_sub, sub_zero] using
      (norm_snd_le (y - (q₀, 0))).trans_lt hn

/-- Constructed data for one finite Cartan column extension. Old columns obey
the original negative ODE; the new column is the literal standard e_n. -/
def ExtensionLaw {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Fin m → Column)
    (v : Fin m → E) (q₀ : E) (a : E × ℂ → Fin (m+1) → Column) (r : ℝ) : Prop :=
  AnalyticOnNhd ℂ a (Metric.ball (q₀, 0) r) ∧
  (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r →
    a (y.1, 0) = Fin.snoc (b y.1) (Pi.single n (1 : ℂ))) ∧
  (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r → a y (Fin.last m) = Pi.single n (1 : ℂ)) ∧
  (∀ (i : Fin m) y, y ∈ Metric.ball (q₀, 0) r →
    HasDerivAt (fun z => a (y.1, z) i.castSucc)
      (fun k => -(∑ l : Fin 10, e y (actualCoefficient n l k) * a y i.castSucc l)) y.2) ∧
  (∀ y ∈ Metric.ball (q₀, 0) r, ∀ (j : Fin (m+1)) (p : RecordPolynomial),
    directional (extendedDirections v j) (fun w => e w p) y =
      ∑ k : Fin 10, a y j k * e y (direction k p))

/-- A finite family has a common positive smaller radius, including m=0. -/
theorem finite_common_radius (m : ℕ) :
    ∀ (R : ℝ), 0 < R → ∀ s : Fin m → ℝ, (∀ i, 0 < s i) →
      ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ i, r ≤ s i := by
  induction m with
  | zero =>
    intro R hR s hs
    exact ⟨R, hR, le_rfl, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro R hR s hs
    obtain ⟨r, hr, hrR, hri⟩ := ih R hR (fun i => s i.castSucc) (fun i => hs i.castSucc)
    refine ⟨min r (s (Fin.last m)), lt_min hr (hs _),
      (min_le_left _ _).trans hrR, ?_⟩
    intro i
    refine Fin.lastCases (min_le_right _ _) (fun j => ?_) i
    exact (min_le_left _ _).trans (hri j)

/-- Actual solution construction for ALL old columns on one common ball.
The only anchor input is the previous-stage anchor. The new time anchor is
derived from the actual original flow equation, not assumed. -/
theorem exists_column_extension {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (e₀ : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E) (R : ℝ) (hR : 0 < R)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) R))
    (hb : AnalyticAt ℂ b q₀)
    (hT : ∀ p y, y ∈ Metric.ball (q₀, 0) R →
      HasDerivAt (fun z : ℂ => e (y.1, z) p) (e y (direction n p)) y.2)
    (h0 : ∀ q ∈ Metric.ball q₀ R, ∀ p, e (q, 0) p = e₀ q p)
    (hanchor : ∀ (i : Fin m) q, q ∈ Metric.ball q₀ R → ∀ p,
      directional (v i) (fun w => e₀ w p) q =
        ∑ k : Fin 10, b q i k * e₀ q (direction k p)) :
    ∃ (a : E × ℂ → Fin (m+1) → Column) (r : ℝ),
      0 < r ∧ r ≤ R ∧ ExtensionLaw n e b v q₀ a r := by
  have hex (i : Fin m) := exists_original_anchored_column n e (fun q => b q i) q₀ R hR (v i)
    he (analyticAt_pi_iff.mp hb i) hT
    (by
      intro q hq p
      have hq0 : (q, (0 : ℂ)) ∈ Metric.ball (q₀, 0) R := by
        simpa only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub,
          Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _)] using hq
      have hinit : (fun w : E => e (w, 0) p) =ᶠ[𝓝 q] (fun w => e₀ w p) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hq) (fun w hw => h0 w hw p)
      unfold parameterEvaluation
      rw [parameter_derivative_initial (fun y => e y p) (fun w => e₀ w p) q (v i)
        (he p (q, 0) hq0) hinit, hanchor i q hq p]
      simp_rw [h0 q hq])
  choose A s hs hsR hA hdata hzero using hex
  obtain ⟨r, hr, hrR, hri⟩ := finite_common_radius m R hR s hs
  have hsub (i : Fin m) : Metric.ball (q₀, (0 : ℂ)) r ⊆ Metric.ball (q₀, 0) (s i) :=
    Metric.ball_subset_ball (hri i)
  have hsubR : Metric.ball (q₀, (0 : ℂ)) r ⊆ Metric.ball (q₀, 0) R :=
    Metric.ball_subset_ball hrR
  let a : E × ℂ → Fin (m+1) → Column :=
    fun y => Fin.snoc (fun i => A i y) (Pi.single n (1 : ℂ))
  refine ⟨a, r, hr, hrR, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply analyticAt_pi_iff.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [a] using! (analyticAt_const : AnalyticAt ℂ
        (fun _ : E × ℂ => (Pi.single n (1 : ℂ) : Column)) y)
    · simpa [a] using! hA i y (hsub i hy)
  · intro y hy
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [a]
    · simpa [a] using (hdata i y (hsub i hy)).1
  · intro y _
    simp [a]
  · intro i y hy
    simpa [a] using! (hdata i y (hsub i hy)).2
  · intro y hy j p
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have ht := (time_slice_hasDerivAt (fun w => e w p) y (he p y (hsubR hy))).unique
        (hT p y (hsubR hy))
      simpa [a, extendedDirections, Pi.single_apply] using ht
    · have hz := sub_eq_zero.mp (hzero i y (hsub i hy) p)
      simpa [a, extendedDirections, jointResidual, parameterEvaluation] using hz

end ProjectiveTwistorEinsteinGerms.OriginalCartanColumnExtension
