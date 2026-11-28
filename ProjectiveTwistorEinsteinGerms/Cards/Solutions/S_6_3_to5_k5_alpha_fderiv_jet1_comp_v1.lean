module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_k5_alpha_fderiv_jet1_comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter

open scoped Topology

/-- K3 with a moving angle: `α(D[x ↦ j¹fₓ(ψ x)] v) = ∂ₓ f(x₀, ψ x₀) v`. -/
private theorem to5_k5Alpha_fderiv_jet1_comp {f : MPt × K5Dir → ℂ} {x₀ : MPt} {ψ : MPt → K5Dir}
    (hf : AnalyticAt ℂ f (x₀, ψ x₀)) (hψ : DifferentiableAt ℂ ψ x₀) (v : MPt) :
    k5AlphaCLM (k5Jet1 (fun q' => f (x₀, q')) (ψ x₀))
        (fderiv ℂ (fun x => k5Jet1 (fun q' => f (x, q')) (ψ x)) x₀ v) =
      fderiv ℂ (fun x => f (x, ψ x₀)) x₀ v := by
  have hpsi : HasFDerivAt (fun x : MPt => (x, ψ x))
      ((ContinuousLinearMap.id ℂ MPt).prod (fderiv ℂ ψ x₀)) x₀ :=
    (hasFDerivAt_id x₀).prodMk hψ.hasFDerivAt
  have tx : Tendsto (fun x : MPt => (x, ψ x)) (𝓝 x₀) (𝓝 (x₀, ψ x₀)) :=
    hpsi.continuousAt.tendsto
  -- the partial derivatives in the angle, read from the total derivative
  have hpart : ∀ᶠ x in 𝓝 x₀, ∀ k : Fin 2,
      fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single k 1) =
        fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single k 1 : K5Dir)) := by
    filter_upwards [tx.eventually hf.eventually_analyticAt] with x hx
    intro k
    have hg : HasFDerivAt (fun q' : K5Dir => (x, q'))
        ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir)) (ψ x) :=
      (hasFDerivAt_const x (ψ x)).prodMk (hasFDerivAt_id (ψ x))
    have hc := (hx.differentiableAt.hasFDerivAt.comp (ψ x) hg).fderiv
    have hfun : (fun q' : K5Dir => f (x, q')) = f ∘ (fun q' : K5Dir => (x, q')) := rfl
    rw [hfun, hc]
    rfl
  have hfd : DifferentiableAt ℂ (fun x : MPt => fderiv ℂ f (x, ψ x)) x₀ :=
    hf.fderiv.differentiableAt.comp x₀ hpsi.differentiableAt
  have hD : ∀ k : Fin 2, DifferentiableAt ℂ
      (fun x : MPt => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single k 1 : K5Dir))) x₀ :=
    fun k => (ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), (Pi.single k 1 : K5Dir))).differentiableAt.comp
      x₀ hfd
  have hH : HasFDerivAt (fun x : MPt => f (x, ψ x))
      ((fderiv ℂ f (x₀, ψ x₀)).comp ((ContinuousLinearMap.id ℂ MPt).prod (fderiv ℂ ψ x₀))) x₀ :=
    hf.differentiableAt.hasFDerivAt.comp x₀ hpsi
  have hψk : ∀ k : Fin 2, HasFDerivAt (fun x : MPt => ψ x k)
      ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀)) x₀ :=
    fun k => hasFDerivAt_pi'.1 hψ.hasFDerivAt k
  let φ : Fin 5 → MPt → ℂ :=
    ![fun x => f (x, ψ x) - ψ x 0 * fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir)), fun x => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir)),
      fun x => ψ x 0, fun x => -fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 1 1 : K5Dir)), fun x => ψ x 1]
  let φ' : Fin 5 → (MPt →L[ℂ] ℂ) :=
    ![(fderiv ℂ f (x₀, ψ x₀)).comp ((ContinuousLinearMap.id ℂ MPt).prod (fderiv ℂ ψ x₀)) -
        (ψ x₀ 0 • fderiv ℂ (fun x : MPt => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir))) x₀ +
          fderiv ℂ f (x₀, ψ x₀) ((0 : MPt), (Pi.single 0 1 : K5Dir)) • (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀)),
      fderiv ℂ (fun x : MPt => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir))) x₀, (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀),
      -fderiv ℂ (fun x : MPt => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 1 1 : K5Dir))) x₀,
      (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀)]
  have hφ : ∀ i, HasFDerivAt (φ i) (φ' i) x₀ := by
    intro i
    fin_cases i
    · exact hH.sub ((hψk 0).mul (hD 0).hasFDerivAt)
    · exact (hD 0).hasFDerivAt
    · exact hψk 0
    · exact (hD 1).hasFDerivAt.neg
    · exact hψk 1
  have hJ' : HasFDerivAt (fun x i => φ i x) (ContinuousLinearMap.pi φ') x₀ :=
    hasFDerivAt_pi.2 hφ
  have hEq : (fun x => k5Jet1 (fun q' => f (x, q')) (ψ x)) =ᶠ[𝓝 x₀] fun x i => φ i x := by
    filter_upwards [hpart] with x hx
    funext i
    have h0 := hx 0
    have h1 := hx 1
    fin_cases i
    · show f (x, ψ x) - ψ x 0 * fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single 0 1) =
        f (x, ψ x) - ψ x 0 * fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir))
      rw [h0]
    · show fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single 0 1) =
        fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir))
      rw [h0]
    · rfl
    · show -fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single 1 1) =
        -fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 1 1 : K5Dir))
      rw [h1]
    · rfl
  -- the target is the derivative of `f` in the direction `(v, 0)`
  have htarget : fderiv ℂ (fun x => f (x, ψ x₀)) x₀ v = fderiv ℂ f (x₀, ψ x₀) (v, 0) := by
    have hg : HasFDerivAt (fun x : MPt => (x, ψ x₀))
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir)) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (ψ x₀) x₀)
    have hc := (hf.differentiableAt.hasFDerivAt.comp x₀ hg).fderiv
    have hfun : (fun x : MPt => f (x, ψ x₀)) = f ∘ (fun x : MPt => (x, ψ x₀)) := rfl
    rw [hfun, hc]
    rfl
  -- splitting the angle part of a direction
  have hsplit : ∀ w : K5Dir, ((v, w) : MPt × K5Dir) = (v, 0) +
      w 0 • ((0 : MPt), (Pi.single 0 1 : K5Dir)) + w 1 • ((0 : MPt), (Pi.single 1 1 : K5Dir)) := by
    intro w
    refine Prod.ext ?_ ?_
    · simp
    · funext k
      fin_cases k <;> simp
  have hlin : fderiv ℂ f (x₀, ψ x₀) (v, fderiv ℂ ψ x₀ v) =
      fderiv ℂ f (x₀, ψ x₀) (v, 0) + fderiv ℂ ψ x₀ v 0 * fderiv ℂ f (x₀, ψ x₀) ((0 : MPt), (Pi.single 0 1 : K5Dir)) +
        fderiv ℂ ψ x₀ v 1 * fderiv ℂ f (x₀, ψ x₀) ((0 : MPt), (Pi.single 1 1 : K5Dir)) := by
    rw [hsplit (fderiv ℂ ψ x₀ v), map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  rw [hEq.fderiv_eq, hJ'.fderiv, htarget]
  have hα : ∀ y w : P9Pt, k5AlphaCLM y w = w 0 + y 2 * w 1 + y 3 * w 4 := fun _ _ => rfl
  have e0 : ContinuousLinearMap.pi φ' v 0 =
      fderiv ℂ f (x₀, ψ x₀) (v, fderiv ℂ ψ x₀ v) -
        (ψ x₀ 0 * fderiv ℂ (fun x : MPt => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir))) x₀ v +
          fderiv ℂ f (x₀, ψ x₀) ((0 : MPt), (Pi.single 0 1 : K5Dir)) * fderiv ℂ ψ x₀ v 0) := rfl
  have e1 : ContinuousLinearMap.pi φ' v 1 = fderiv ℂ (fun x : MPt => fderiv ℂ f (x, ψ x) ((0 : MPt), (Pi.single 0 1 : K5Dir))) x₀ v := rfl
  have e4 : ContinuousLinearMap.pi φ' v 4 = fderiv ℂ ψ x₀ v 1 := rfl
  have e2 : k5Jet1 (fun q' => f (x₀, q')) (ψ x₀) 2 = ψ x₀ 0 := rfl
  have e3 : k5Jet1 (fun q' => f (x₀, q')) (ψ x₀) 3 = -fderiv ℂ f (x₀, ψ x₀) ((0 : MPt), (Pi.single 1 1 : K5Dir)) := by
    show -fderiv ℂ (fun q' => f (x₀, q')) (ψ x₀) (Pi.single 1 1) = -fderiv ℂ f (x₀, ψ x₀) ((0 : MPt), (Pi.single 1 1 : K5Dir))
    rw [hpart.self_of_nhds 1]
  rw [hα, e0, e1, e4, e2, e3, hlin]
  ring

/-- The card `T_6_3_to5_k5_alpha_fderiv_jet1_comp`. -/
theorem S_6_3_to5_k5_alpha_fderiv_jet1_comp_v1 :
    T_6_3_to5_k5_alpha_fderiv_jet1_comp := by
  unfold T_6_3_to5_k5_alpha_fderiv_jet1_comp
  intro f x₀ ψ hf hψ v
  exact @to5_k5Alpha_fderiv_jet1_comp f x₀ ψ hf hψ v

end ProjectiveTwistorEinsteinGerms.Cards
