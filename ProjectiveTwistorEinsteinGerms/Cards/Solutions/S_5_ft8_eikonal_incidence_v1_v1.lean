module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft8_eikonal_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Proof of `T_5_ft8_eikonal_incidence_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Matrix Amplitude Metric Filter
open scoped Topology ContDiff

private theorem ft8_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft8_rayClauses_of_hyp_proof {M : ℕ} {C : GenerationStage M}
    {L : RawSourceOpticalLift} {ρ : K5Chart → P9Pt → ℝ} (h : FT8RayHyp C L ρ) :
    ∀ i j, ∀ z ∈ C.overlap i j,
      (ft8DirFill L).hitTime 0 i j z ∈ Metric.ball (0 : ℂ) (ρ i z) ∧
      IsPreconnected (Metric.ball (0 : ℂ) (ρ i z)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (ρ i z), ∀ m : Fin 5,
        jetTrunc M (fun ε => k5Jet1 ((ft8DirFill L).graph ε i ((ft8DirFill L).rayPoint ε i z t))
          ![((ft8DirFill L).rayDir ε i z t).1, ((ft8DirFill L).rayDir ε i z t).2] m) =
          jetTrunc M (fun _ => z m)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) (ρ i z), ∀ v : MPt,
        jetTrunc M (fun ε =>
          metricPair ((ft8DirFill L).auxMetric ε ((ft8DirFill L).rayPoint ε i z t))
            (deriv ((ft8DirFill L).rayPoint ε i z) t) v) =
        jetTrunc M (fun ε =>
          fderiv ℂ (fun y => (ft8DirFill L).graph ε i y
              ![((ft8DirFill L).rayDir ε i z t).1, ((ft8DirFill L).rayDir ε i z t).2])
            ((ft8DirFill L).rayPoint ε i z t) v)) ∧
      (∀ b : Index, jetTrunc M (fun ε =>
          (ft8DirFill L).rayPoint ε i z ((ft8DirFill L).hitTime ε i j z) b) =
        jetTrunc M (fun ε => match (ft8DirFill L).raw ε with
          | (_, _, φ, _, _, _, _, _, _, _, _) => (ft8DirFill L).rayPoint ε j (φ i j z) 0 b)) := by
  intro i j z hz
  obtain ⟨-, hhit, hvel, hinc, hland, -⟩ := h i j z hz
  exact ⟨mem_ball_zero_iff.2 hhit, (convex_ball (0 : ℂ) (ρ i z)).isPreconnected,
    fun t ht m => hinc t ht m,
    fun t ht v => ft8_jetTrunc_congr M (hvel.mono fun ε hε => hε t ht v), hland⟩

private theorem ft8_jet_along_proof
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (h_hom : T_6_jet_trunc_ring_hom)
    (M : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (F : ℂ × E → ℂ) (p : ℂ → E) (hF : AnalyticAt ℂ F (0, p 0))
    (hp : AnalyticAt ℂ p 0) (hjet : ∀ᶠ x in 𝓝 (p 0), jetTrunc M (fun ε => F (ε, x)) = 0) :
    jetTrunc M (fun ε => F (ε, p ε)) = 0 := by
  have hT : AnalyticAt ℂ (fun q : ℂ × E => q + ((0 : ℂ), p 0)) (0, 0) :=
    analyticAt_id.add analyticAt_const
  have hF0 : AnalyticAt ℂ F ((fun q : ℂ × E => q + ((0 : ℂ), p 0)) (0, 0)) := by
    simpa using hF
  have hF' : AnalyticAt ℂ (fun q : ℂ × E => F (q + ((0 : ℂ), p 0))) (0, 0) :=
    hF0.comp (f := fun q : ℂ × E => q + ((0 : ℂ), p 0)) (x := ((0 : ℂ), (0 : E))) hT
  have hc : Tendsto (fun x : E => x + p 0) (𝓝 0) (𝓝 (p 0)) := by
    have h := (tendsto_id (x := 𝓝 (0 : E))).add_const (p 0)
    rw [zero_add] at h
    exact h
  have hjet' : ∀ᶠ x in 𝓝 (0 : E),
      jetTrunc M (fun ε => (fun q : ℂ × E => F (q + ((0 : ℂ), p 0))) (ε, x)) = 0 := by
    refine (hc.eventually hjet).mono fun x hx => ?_
    simpa using hx
  obtain ⟨Q, hQ, hEq⟩ := h_jvf M (fun q : ℂ × E => F (q + ((0 : ℂ), p 0))) hF' hjet'
  have h2 : Tendsto (fun ε : ℂ => p ε - p 0) (𝓝 0) (𝓝 0) := by
    have h := hp.continuousAt.tendsto.sub_const (p 0)
    rw [sub_self] at h
    exact h
  have hg : Tendsto (fun ε : ℂ => ((ε, p ε - p 0) : ℂ × E)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : E))) :=
    (tendsto_id (x := 𝓝 (0 : ℂ))).prodMk_nhds h2
  have hga : AnalyticAt ℂ (fun ε : ℂ => ((ε, p ε - p 0) : ℂ × E)) 0 :=
    analyticAt_id.prod (hp.sub analyticAt_const)
  have hQ0 : AnalyticAt ℂ Q ((fun ε : ℂ => ((ε, p ε - p 0) : ℂ × E)) 0) := by
    simpa using hQ
  have hpa : AnalyticAt ℂ (fun ε : ℂ => ((ε, p ε) : ℂ × E)) 0 := analyticAt_id.prod hp
  have hF1 : AnalyticAt ℂ F ((fun ε : ℂ => ((ε, p ε) : ℂ × E)) 0) := hF
  have hfa : AnalyticAt ℂ (fun ε => F (ε, p ε)) 0 :=
    hF1.comp (f := fun ε : ℂ => ((ε, p ε) : ℂ × E)) (x := (0 : ℂ)) hpa
  have hcong : JetCongruent M (fun ε => F (ε, p ε)) (fun _ => (0 : ℂ)) := by
    refine ⟨fun ε => Q (ε, p ε - p 0),
      hQ0.comp (f := fun ε : ℂ => ((ε, p ε - p 0) : ℂ × E)) (x := (0 : ℂ)) hga, ?_⟩
    refine (hg.eventually hEq).mono fun ε hε => ?_
    have e1 : F (ε, p ε) = F ((ε, p ε - p 0) + ((0 : ℂ), p 0)) := by simp
    have e2 : F ((ε, p ε - p 0) + ((0 : ℂ), p 0)) = ε ^ (M + 1) * Q (ε, p ε - p 0) := hε
    simp only [sub_zero, smul_eq_mul]
    rw [e1, e2]
  rw [(h_cong M _ _ hfa analyticAt_const).mpr hcong,
    (h_hom M _ _ hfa hfa).2.2 0, map_zero]

private theorem ft8_jet_const_of_deriv
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_trunc : T_6_jet_coeff_trunc_formula)
    (M : ℕ) (F : ℂ × ℂ → ℂ) {r : ℝ} (hr : 0 < r) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Ω))
    (hd : ∀ t ∈ Ω, jetTrunc M (fun ε => deriv (fun s => F (ε, s)) t) =
      jetTrunc M (fun _ => (0 : ℂ)))
    {t₀ t : ℂ} (ht₀ : t₀ ∈ Ω) (ht : t ∈ Ω) :
    jetTrunc M (fun ε => F (ε, t)) = jetTrunc M (fun ε => F (ε, t₀)) := by
  obtain ⟨hA, hD⟩ := h_amp ℂ Ω r F hΩ hr hF
  have hc : ∀ k, k ≤ M →
      ampTaylorCoeff (fun ε => F (ε, t)) k = ampTaylorCoeff (fun ε => F (ε, t₀)) k := by
    intro k hk
    have hz : ∀ s ∈ Ω, deriv (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) s = 0 := by
      intro s hs
      have e1 := hD k 1 s hs (fun _ => 1)
      simp only [iteratedFDeriv_one_apply] at e1
      have e3 := h_trunc M (fun ε => deriv (fun y => F (ε, y)) s) k
      rw [hd s hs, h_trunc M (fun _ => (0 : ℂ)) k] at e3
      simp only [hk, ↓reduceIte] at e3
      have e4 : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
        unfold ampTaylorCoeff
        rw [iteratedDeriv_const, ite_self, smul_zero]
      show fderiv ℂ (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) s 1 = 0
      rw [e1]
      exact e3.symm.trans e4
    exact IsOpen.is_const_of_deriv_eq_zero (f := fun y => ampTaylorCoeff (fun ε => F (ε, y)) k)
      hΩ hΩc (fun s hs => (hA k s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [Pi.zero_apply]; exact hz s hs) ht ht₀
  unfold jetTrunc jetTruncPoly
  congr 1
  exact Finset.sum_congr rfl fun n hn => by
    rw [hc n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]

private theorem ft8_label_hasDerivAt (g : MPt → K5Dir → ℂ) (q : K5Dir) (x : ℂ → MPt) (t : ℂ)
    (hx : DifferentiableAt ℂ x t)
    (h0 : DifferentiableAt ℂ (fun y => g y q) (x t))
    (h1 : DifferentiableAt ℂ (fun y => fderiv ℂ (g y) q (Pi.single 0 1)) (x t))
    (h2 : DifferentiableAt ℂ (fun y => fderiv ℂ (g y) q (Pi.single 1 1)) (x t)) (m : Fin 5) :
    HasDerivAt (fun s => k5Jet1 (g (x s)) q m) (ft8LabelRate g q (x t) (deriv x t) m) t := by
  have d0 : HasDerivAt (fun s => g (x s) q) (fderiv ℂ (fun y => g y q) (x t) (deriv x t)) t :=
    h0.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  have d1 : HasDerivAt (fun s => fderiv ℂ (g (x s)) q (Pi.single 0 1))
      (fderiv ℂ (fun y => fderiv ℂ (g y) q (Pi.single 0 1)) (x t) (deriv x t)) t :=
    h1.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  have d2 : HasDerivAt (fun s => fderiv ℂ (g (x s)) q (Pi.single 1 1))
      (fderiv ℂ (fun y => fderiv ℂ (g y) q (Pi.single 1 1)) (x t) (deriv x t)) t :=
    h2.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  fin_cases m
  · exact d0.sub (d1.const_mul (q 0))
  · exact d1
  · exact hasDerivAt_const t (q 0)
  · exact d2.neg
  · exact hasDerivAt_const t (q 1)

private theorem ft8_incidence_of_rate
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_trunc : T_6_jet_coeff_trunc_formula)
    {M : ℕ} (L : RawSourceOpticalLift) (i : K5Chart) (z : P9Pt)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hA : ∀ m : Fin 5, AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      k5Jet1 (L.graph p.1 i (L.rayPoint p.1 i z p.2)) ![z 2, z 4] m)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) ρ))
    (hD : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ Metric.ball (0 : ℂ) ρ,
      DifferentiableAt ℂ (L.rayPoint ε i z) t ∧
      DifferentiableAt ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) ∧
      DifferentiableAt ℂ (fun y => fderiv ℂ (L.graph ε i y) ![z 2, z 4] (Pi.single 0 1))
        (L.rayPoint ε i z t) ∧
      DifferentiableAt ℂ (fun y => fderiv ℂ (L.graph ε i y) ![z 2, z 4] (Pi.single 1 1))
        (L.rayPoint ε i z t))
    (hrate : ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => ft8LabelRate (L.graph ε i) ![z 2, z 4] (L.rayPoint ε i z t)
        (deriv (L.rayPoint ε i z) t) m) = jetTrunc M (fun _ => (0 : ℂ)))
    (h0 : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z 0)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m) := by
  intro t ht m
  rw [← h0 m]
  refine ft8_jet_const_of_deriv h_amp h_trunc M (fun p : ℂ × ℂ =>
    k5Jet1 (L.graph p.1 i (L.rayPoint p.1 i z p.2)) ![z 2, z 4] m) hr Metric.isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected (hA m) ?_ (Metric.mem_ball_self hρ) ht
  intro s hs
  have e : (fun ε => deriv (fun s' => k5Jet1 (L.graph ε i (L.rayPoint ε i z s')) ![z 2, z 4] m) s)
      =ᶠ[𝓝 0] (fun ε => ft8LabelRate (L.graph ε i) ![z 2, z 4] (L.rayPoint ε i z s)
        (deriv (L.rayPoint ε i z) s) m) :=
    hD.mono fun ε hε => (ft8_label_hasDerivAt (L.graph ε i) ![z 2, z 4] (L.rayPoint ε i z) s
      (hε s hs).1 (hε s hs).2.1 (hε s hs).2.2.1 (hε s hs).2.2.2 m).deriv
  exact (ft8_jetTrunc_congr M e).trans (hrate s hs m)

private theorem ft8_partial_fst (G : MPt × K5Dir → ℂ) (y : MPt) (q : K5Dir)
    (hd : DifferentiableAt ℂ G (y, q)) (v : MPt) :
    fderiv ℂ (fun y' => G (y', q)) y v = fderiv ℂ G (y, q) (v, 0) := by
  have h : HasFDerivAt (fun y' => G (y', q))
      ((fderiv ℂ G (y, q)).comp (ContinuousLinearMap.inl ℂ MPt K5Dir)) y :=
    hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y q)
  rw [h.fderiv]
  simp

private theorem ft8_partial_snd (G : MPt × K5Dir → ℂ) (y : MPt) (q : K5Dir)
    (hd : DifferentiableAt ℂ G (y, q)) (u : K5Dir) :
    fderiv ℂ (fun q' => G (y, q')) q u = fderiv ℂ G (y, q) (0, u) := by
  have h : HasFDerivAt (fun q' => G (y, q'))
      ((fderiv ℂ G (y, q)).comp (ContinuousLinearMap.inr ℂ MPt K5Dir)) q :=
    hd.hasFDerivAt.comp q (hasFDerivAt_prodMk_right y q)
  rw [h.fderiv]
  simp

private theorem ft8_clm_expand (L : MPt →L[ℂ] ℂ) (v : MPt) :
    L v = v ⬝ᵥ fun j => L (Pi.single j 1) := by
  have hv : v = ∑ j : Index, v j • (Pi.single j (1 : ℂ) : MPt) := by
    funext b
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]

private theorem ft8_sym_sum (A : Matrix Index Index ℂ) (hA : Aᵀ = A) (l l' : Index → ℂ) :
    ∑ i : Index, (l' i * ∑ j : Index, A i j * l j + l i * ∑ j : Index, A i j * l' j) =
      2 * ∑ i : Index, (A *ᵥ l) i * l' i := by
  have hs : ∀ i j, A i j = A j i := fun i j => by
    have h := congrFun (congrFun hA j) i
    rw [Matrix.transpose_apply] at h
    exact h
  have h2 : ∑ i : Index, l i * ∑ j : Index, A i j * l' j =
      ∑ i : Index, l' i * ∑ j : Index, A i j * l j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  show _ = 2 * ∑ i : Index, (∑ j : Index, A i j * l j) * l' i
  rw [Finset.sum_add_distrib, h2, ← two_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem ft8_eikonal_line (G : MPt × K5Dir → ℂ) (y : MPt) (q e : K5Dir)
    (hG : AnalyticAt ℂ G (y, q)) (A : Matrix Index Index ℂ) (hA : Aᵀ = A) :
    HasDerivAt (fun s : ℂ => ft8Eik G A y (q + s • e))
      (2 * fderiv ℂ (fun y' => fderiv ℂ (fun q' => G (y', q')) q e) y (A *ᵥ ft8Ell G y q)) 0 := by
  have hev : ∀ᶠ p in 𝓝 (y, q), AnalyticAt ℂ G p := hG.eventually_analyticAt
  have hsym : IsSymmSndFDerivAt ℂ G (y, q) :=
    (hG.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  have hD2 : HasFDerivAt (fderiv ℂ G) (fderiv ℂ (fderiv ℂ G) (y, q)) (y, q) :=
    hG.fderiv.differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℂ => s • e) ((1 : ℂ) • e) 0 :=
    (hasDerivAt_id' (x := (0 : ℂ))).smul_const e
  rw [one_smul] at h1
  have hline : HasDerivAt (fun s : ℂ => q + s • e) e 0 := (hasDerivAt_const_add_iff q).2 h1
  have hc : HasDerivAt (fun s : ℂ => ((y, q + s • e) : MPt × K5Dir))
      (ContinuousLinearMap.inr ℂ MPt K5Dir e) 0 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) y (q + (0 : ℂ) • e)).comp_hasDerivAt (0 : ℂ) hline
  have hc0 : ((y, q) : MPt × K5Dir) = (fun s : ℂ => ((y, q + s • e) : MPt × K5Dir)) 0 := by simp
  have hev' : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ G (y, q + s • e) := by
    have h := hev
    rw [hc0] at h
    exact Filter.Tendsto.eventually hc.continuousAt h
  have hell : ∀ i : Index, HasDerivAt (fun s : ℂ => ft8Ell G y (q + s • e) i)
      (fderiv ℂ (fderiv ℂ G) (y, q) (ContinuousLinearMap.inr ℂ MPt K5Dir e)
        ((Pi.single i 1 : MPt), (0 : K5Dir))) 0 := by
    intro i
    have hφ : HasDerivAt (fun s : ℂ =>
        fderiv ℂ G (y, q + s • e) ((Pi.single i 1 : MPt), (0 : K5Dir)))
        (fderiv ℂ (fderiv ℂ G) (y, q) (ContinuousLinearMap.inr ℂ MPt K5Dir e)
          ((Pi.single i 1 : MPt), (0 : K5Dir))) 0 :=
      (ContinuousLinearMap.apply ℂ ℂ
        ((Pi.single i 1 : MPt), (0 : K5Dir))).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
        (hD2.comp_hasDerivAt_of_eq (0 : ℂ) hc hc0)
    refine hφ.congr_of_eventuallyEq ?_
    exact hev'.mono fun s hs =>
      ft8_partial_fst G y (q + s • e) hs.differentiableAt (Pi.single i 1)
  have hE : HasDerivAt (fun s : ℂ => ∑ i : Index, ft8Ell G y (q + s • e) i *
      ∑ j : Index, A i j * ft8Ell G y (q + s • e) j)
      (∑ i : Index, (fderiv ℂ (fderiv ℂ G) (y, q) (ContinuousLinearMap.inr ℂ MPt K5Dir e)
          ((Pi.single i 1 : MPt), (0 : K5Dir)) *
          ∑ j : Index, A i j * ft8Ell G y (q + (0 : ℂ) • e) j +
        ft8Ell G y (q + (0 : ℂ) • e) i * ∑ j : Index, A i j *
          fderiv ℂ (fderiv ℂ G) (y, q) (ContinuousLinearMap.inr ℂ MPt K5Dir e)
            ((Pi.single j 1 : MPt), (0 : K5Dir)))) 0 :=
    HasDerivAt.fun_sum fun i _ => (hell i).mul
      (HasDerivAt.fun_sum fun j _ => (hell j).const_mul (A i j))
  simp only [zero_smul, add_zero] at hE
  refine hE.congr_deriv ?_
  refine (ft8_sym_sum A hA _ _).trans ?_
  congr 1
  have hh : HasFDerivAt (fun y' => fderiv ℂ (fun q' => G (y', q')) q e)
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), e)).comp
        ((fderiv ℂ (fderiv ℂ G) (y, q)).comp (ContinuousLinearMap.inl ℂ MPt K5Dir))) y := by
    have h2 : HasFDerivAt (fun y' => fderiv ℂ G (y', q) ((0 : MPt), e))
        ((ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), e)).comp
          ((fderiv ℂ (fderiv ℂ G) (y, q)).comp (ContinuousLinearMap.inl ℂ MPt K5Dir))) y :=
      (ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), e)).hasFDerivAt.comp y
        (hD2.comp y (hasFDerivAt_prodMk_left y q))
    refine h2.congr_of_eventuallyEq ?_
    have hcy : Filter.Tendsto (fun y' : MPt => ((y', q) : MPt × K5Dir)) (𝓝 y) (𝓝 (y, q)) :=
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) y q).continuousAt
    exact (hcy.eventually hev).mono fun y' hy' => ft8_partial_snd G y' q hy'.differentiableAt e
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hsym (ContinuousLinearMap.inl ℂ MPt K5Dir (A *ᵥ ft8Ell G y q)) ((0 : MPt), e)]
  have hw : ∀ v : MPt, v = ∑ i : Index, v i • (Pi.single i 1 : MPt) := fun v => by
    funext b
    simp [Pi.single_apply]
  conv_rhs => rw [hw (A *ᵥ ft8Ell G y q), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]

private theorem ft8_rate_of_eikonal (G : MPt × K5Dir → ℂ) (y w : MPt) (q : K5Dir)
    (hG : AnalyticAt ℂ G (y, q)) (m : Matrix Index Index ℂ) (hm : mᵀ = m) (hdet : m.det ≠ 0)
    (hvel : ∀ v : MPt, metricPair m w v = fderiv ℂ (fun y' => G (y', q)) y v) :
    ft8LabelRate (fun y' q' => G (y', q')) q y w 0 = ft8Eik G m⁻¹ y q -
        q 0 * (deriv (fun s : ℂ => ft8Eik G m⁻¹ y (q + s • Pi.single 0 1)) 0 / 2) ∧
      ft8LabelRate (fun y' q' => G (y', q')) q y w 1 =
        deriv (fun s : ℂ => ft8Eik G m⁻¹ y (q + s • Pi.single 0 1)) 0 / 2 ∧
      ft8LabelRate (fun y' q' => G (y', q')) q y w 2 = 0 ∧
      ft8LabelRate (fun y' q' => G (y', q')) q y w 3 =
        -(deriv (fun s : ℂ => ft8Eik G m⁻¹ y (q + s • Pi.single 1 1)) 0 / 2) ∧
      ft8LabelRate (fun y' q' => G (y', q')) q y w 4 = 0 := by
  have hmw : m *ᵥ w = ft8Ell G y q := by
    funext j
    have h := hvel (Pi.single j 1)
    rw [metricPair, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hm] at h
    show (m *ᵥ w) j = fderiv ℂ (fun y' => G (y', q)) y (Pi.single j 1)
    simpa using h
  have hw : w = m⁻¹ *ᵥ ft8Ell G y q := by
    rw [← hmw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hsi : (m⁻¹)ᵀ = m⁻¹ := by rw [Matrix.transpose_nonsing_inv, hm]
  have d0 := (ft8_eikonal_line G y q (Pi.single 0 1) hG m⁻¹ hsi).deriv
  have d1 := (ft8_eikonal_line G y q (Pi.single 1 1) hG m⁻¹ hsi).deriv
  rw [← hw] at d0 d1
  have r0 : ft8LabelRate (fun y' q' => G (y', q')) q y w 0 =
      fderiv ℂ (fun y' => G (y', q)) y w -
        q 0 * fderiv ℂ (fun y' => fderiv ℂ (fun q' => G (y', q')) q (Pi.single 0 1)) y w := rfl
  have r1 : ft8LabelRate (fun y' q' => G (y', q')) q y w 1 =
      fderiv ℂ (fun y' => fderiv ℂ (fun q' => G (y', q')) q (Pi.single 0 1)) y w := rfl
  have r3 : ft8LabelRate (fun y' q' => G (y', q')) q y w 3 =
      -fderiv ℂ (fun y' => fderiv ℂ (fun q' => G (y', q')) q (Pi.single 1 1)) y w := rfl
  have hE : fderiv ℂ (fun y' => G (y', q)) y w = ft8Eik G m⁻¹ y q := by
    rw [ft8_clm_expand, hw, dotProduct_comm]
    rfl
  refine ⟨?_, ?_, rfl, ?_, rfl⟩
  · rw [r0, d0, hE]; ring
  · rw [r1, d0]; ring
  · rw [r3, d1]; ring

private theorem ft8_partial_fst_differentiableAt (G : MPt × K5Dir → ℂ) (y : MPt) (q : K5Dir)
    (hG : AnalyticAt ℂ G (y, q)) : DifferentiableAt ℂ (fun y' => G (y', q)) y :=
  (hG.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y q)).differentiableAt

private theorem ft8_partial_snd_differentiableAt (G : MPt × K5Dir → ℂ) (y : MPt) (q e : K5Dir)
    (hG : AnalyticAt ℂ G (y, q)) :
    DifferentiableAt ℂ (fun y' => fderiv ℂ (fun q' => G (y', q')) q e) y := by
  have hev : ∀ᶠ p in 𝓝 (y, q), AnalyticAt ℂ G p := hG.eventually_analyticAt
  have hD2 : HasFDerivAt (fderiv ℂ G) (fderiv ℂ (fderiv ℂ G) (y, q)) (y, q) :=
    hG.fderiv.differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y' => fderiv ℂ G (y', q) ((0 : MPt), e))
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), e)).comp
        ((fderiv ℂ (fderiv ℂ G) (y, q)).comp (ContinuousLinearMap.inl ℂ MPt K5Dir))) y :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : MPt), e)).hasFDerivAt.comp y
      (hD2.comp y (hasFDerivAt_prodMk_left y q))
  have hcy : Filter.Tendsto (fun y' : MPt => ((y', q) : MPt × K5Dir)) (𝓝 y) (𝓝 (y, q)) :=
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) y q).continuousAt
  exact (h2.congr_of_eventuallyEq ((hcy.eventually hev).mono fun y' hy' =>
    ft8_partial_snd G y' q hy'.differentiableAt e)).differentiableAt

private theorem ft8_jet_lin (h_hom : T_6_jet_trunc_ring_hom)
    (M : ℕ) (f g : ℂ → ℂ) (a b : ℂ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h1 : jetTrunc M f = jetTrunc M (fun _ => (0 : ℂ)))
    (h2 : jetTrunc M g = jetTrunc M (fun _ => (0 : ℂ))) :
    jetTrunc M (fun ε => a * f ε + b * g ε) = jetTrunc M (fun _ => (0 : ℂ)) := by
  have hadd : jetTrunc M (fun ε => a * f ε + b * g ε) =
      jetTrunc M (fun ε => a * f ε) + jetTrunc M (fun ε => b * g ε) :=
    (h_hom M (fun ε => a * f ε) (fun ε => b * g ε)
      (analyticAt_const.fun_mul hf) (analyticAt_const.fun_mul hg)).1
  have hmf : jetTrunc M (fun ε => a * f ε) = jetTrunc M (fun _ => a) * jetTrunc M f :=
    (h_hom M (fun _ => a) f analyticAt_const hf).2.1
  have hmg : jetTrunc M (fun ε => b * g ε) = jetTrunc M (fun _ => b) * jetTrunc M g :=
    (h_hom M (fun _ => b) g analyticAt_const hg).2.1
  have hz : jetTrunc M (fun _ => (0 : ℂ)) = 0 := by
    rw [(h_hom M f g hf hg).2.2 0, map_zero]
  rw [hadd, hmf, hmg, h1, h2, hz, mul_zero, mul_zero, add_zero]

private theorem ft8_rate_lin (G : MPt × K5Dir → ℂ) (y w : MPt) (q : K5Dir)
    (hG : AnalyticAt ℂ G (y, q)) (m : Matrix Index Index ℂ) (hm : mᵀ = m) (hdet : m.det ≠ 0)
    (hvel : ∀ v : MPt, metricPair m w v = fderiv ℂ (fun y' => G (y', q)) y v) :
    ft8LabelRate (fun y' q' => G (y', q')) q y w 0 = 1 * ft8Eik G m⁻¹ y q +
        (-(q 0 / 2)) * deriv (fun s : ℂ => ft8Eik G m⁻¹ y (q + s • Pi.single 0 1)) 0 ∧
      ft8LabelRate (fun y' q' => G (y', q')) q y w 1 = 0 * ft8Eik G m⁻¹ y q +
        (1 / 2) * deriv (fun s : ℂ => ft8Eik G m⁻¹ y (q + s • Pi.single 0 1)) 0 ∧
      ft8LabelRate (fun y' q' => G (y', q')) q y w 3 = 0 * ft8Eik G m⁻¹ y q +
        (-(1 / 2)) * deriv (fun s : ℂ => ft8Eik G m⁻¹ y (q + s • Pi.single 1 1)) 0 := by
  obtain ⟨h0, h1, -, h3, -⟩ := ft8_rate_of_eikonal G y w q hG m hm hdet hvel
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; ring
  · rw [h1]; ring
  · rw [h3]; ring

private theorem ft8_incidence_of_eikonal_proof
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_trunc : T_6_jet_coeff_trunc_formula)
    (h_hom : T_6_jet_trunc_ring_hom)
    {M : ℕ} (L : RawSourceOpticalLift) (i : K5Chart) (z : P9Pt)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hA : ∀ m : Fin 5, AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      k5Jet1 (L.graph p.1 i (L.rayPoint p.1 i z p.2)) ![z 2, z 4] m)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) ρ))
    (hray : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ Metric.ball (0 : ℂ) ρ,
      DifferentiableAt ℂ (L.rayPoint ε i z) t ∧
      AnalyticAt ℂ (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.rayPoint ε i z t, ![z 2, z 4]) ∧
      (L.auxMetric ε (L.rayPoint ε i z t))ᵀ = L.auxMetric ε (L.rayPoint ε i z t) ∧
      (L.auxMetric ε (L.rayPoint ε i z t)).det ≠ 0 ∧
      ∀ v : MPt, metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
        fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v)
    (hE0 : ∀ t ∈ Metric.ball (0 : ℂ) ρ,
      AnalyticAt ℂ (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4]) 0 ∧
      jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4]) =
        jetTrunc M (fun _ => (0 : ℂ)))
    (hEd : ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ a : Fin 2,
      AnalyticAt ℂ (fun ε => deriv (fun s : ℂ => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
        (![z 2, z 4] + s • Pi.single a 1)) 0) 0 ∧
      jetTrunc M (fun ε => deriv (fun s : ℂ => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
        (![z 2, z 4] + s • Pi.single a 1)) 0) = jetTrunc M (fun _ => (0 : ℂ)))
    (h0 : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z 0)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m) := by
  refine ft8_incidence_of_rate h_amp h_trunc L i z hr hρ hA ?_ ?_ h0
  · refine hray.mono fun ε hε t ht => ?_
    obtain ⟨hx, hG, -, -, -⟩ := hε t ht
    exact ⟨hx, ft8_partial_fst_differentiableAt _ _ _ hG,
      ft8_partial_snd_differentiableAt _ _ _ _ hG, ft8_partial_snd_differentiableAt _ _ _ _ hG⟩
  · intro t ht m
    have key : ∀ᶠ ε in 𝓝 (0 : ℂ),
        ft8LabelRate (L.graph ε i) ![z 2, z 4] (L.rayPoint ε i z t)
            (deriv (L.rayPoint ε i z) t) 0 =
          1 * ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
            (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4] +
          (-(![z 2, z 4] 0 / 2)) * deriv (fun s : ℂ =>
            ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
              (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
              (![z 2, z 4] + s • Pi.single 0 1)) 0 ∧
        ft8LabelRate (L.graph ε i) ![z 2, z 4] (L.rayPoint ε i z t)
            (deriv (L.rayPoint ε i z) t) 1 =
          0 * ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
            (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4] +
          (1 / 2) * deriv (fun s : ℂ =>
            ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
              (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
              (![z 2, z 4] + s • Pi.single 0 1)) 0 ∧
        ft8LabelRate (L.graph ε i) ![z 2, z 4] (L.rayPoint ε i z t)
            (deriv (L.rayPoint ε i z) t) 3 =
          0 * ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
            (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4] +
          (-(1 / 2)) * deriv (fun s : ℂ =>
            ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
              (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
              (![z 2, z 4] + s • Pi.single 1 1)) 0 := by
      refine hray.mono fun ε hε => ?_
      obtain ⟨-, hG, hs, hd, hv⟩ := hε t ht
      exact ft8_rate_lin _ _ _ _ hG _ hs hd hv
    fin_cases m
    · exact (ft8_jetTrunc_congr M (key.mono fun ε hε => hε.1)).trans
        (ft8_jet_lin h_hom M _ _ _ _ (hE0 t ht).1 (hEd t ht 0).1 (hE0 t ht).2 (hEd t ht 0).2)
    · exact (ft8_jetTrunc_congr M (key.mono fun ε hε => hε.2.1)).trans
        (ft8_jet_lin h_hom M _ _ _ _ (hE0 t ht).1 (hEd t ht 0).1 (hE0 t ht).2 (hEd t ht 0).2)
    · rfl
    · exact (ft8_jetTrunc_congr M (key.mono fun ε hε => hε.2.2)).trans
        (ft8_jet_lin h_hom M _ _ _ _ (hE0 t ht).1 (hEd t ht 1).1 (hE0 t ht).2 (hEd t ht 1).2)
    · rfl

private theorem ft9i_prod_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type}
    (s : Finset κ) (f : κ → E → ℂ) {D : Set E} (h : ∀ i ∈ s, DifferentiableOn ℂ (f i) D) :
    DifferentiableOn ℂ (fun q => ∏ i ∈ s, f i q) D := by
  have h1 : DifferentiableOn ℂ (∏ i ∈ s, f i) D :=
    Finset.prod_induction f (fun φ : E → ℂ => DifferentiableOn ℂ φ D)
      (fun a b ha hb => ha.mul hb) (differentiableOn_const 1) h
  have e : (fun q => ∏ i ∈ s, f i q) = ∏ i ∈ s, f i := funext fun q => by simp
  rw [e]
  exact h1

private theorem ft9i_det_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : E → Matrix κ κ ℂ) {D : Set E}
    (h : ∀ a b, DifferentiableOn ℂ (fun q => A q a b) D) :
    DifferentiableOn ℂ (fun q => (A q).det) D := by
  have e : (fun q => (A q).det) = fun q => ∑ σ : Equiv.Perm κ,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A q (σ i) i :=
    funext fun q => Matrix.det_apply' (A q)
  rw [e]
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
      (ft9i_prod_diff Finset.univ (fun i q => A q (σ i) i) fun i _ => h (σ i) i)

private theorem ft9i_inv_entry_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : Type} [Fintype κ] [DecidableEq κ] (A : E → Matrix κ κ ℂ) {D : Set E}
    (h : ∀ a b, DifferentiableOn ℂ (fun q => A q a b) D) (hdet : ∀ q ∈ D, (A q).det ≠ 0)
    (k j : κ) : DifferentiableOn ℂ (fun q => (A q)⁻¹ k j) D := by
  have e : (fun q => (A q)⁻¹ k j) =
      fun q => ((A q).det)⁻¹ * ((A q).updateRow j (Pi.single k 1)).det := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_apply]
  have hU : ∀ a b, DifferentiableOn ℂ (fun q => (A q).updateRow j (Pi.single k 1) a b) D := by
    intro a b
    by_cases hab : a = j
    · have e2 : (fun q => (A q).updateRow j (Pi.single k 1) a b) =
          fun _ => (Pi.single k (1 : ℂ) : κ → ℂ) b := by
        funext q
        rw [hab, Matrix.updateRow_self]
      rw [e2]
      exact differentiableOn_const _
    · have e2 : (fun q => (A q).updateRow j (Pi.single k 1) a b) = fun q => A q a b := by
        funext q
        rw [Matrix.updateRow_ne hab]
      rw [e2]
      exact h a b
  rw [e]
  exact ((ft9i_det_diff A h).inv hdet).mul
    (ft9i_det_diff (fun q => (A q).updateRow j (Pi.single k 1)) hU)

private theorem ft9i_fderiv_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (G : E → ℂ) (e : F → E) (Le : F →L[ℂ] E) (u : F)
    (hG : DifferentiableAt ℂ G (e u)) (he : HasFDerivAt e Le u) (w : F) :
    fderiv ℂ (fun u' => G (e u')) u w = fderiv ℂ G (e u) (Le w) := by
  have h : HasFDerivAt (fun u' => G (e u')) ((fderiv ℂ G (e u)).comp Le) u :=
    hG.hasFDerivAt.comp u he
  rw [h.fderiv, ContinuousLinearMap.comp_apply]

private def ft9iG3 (L : RawSourceOpticalLift) (i : K5Chart) : ℂ × MPt × K5Dir → ℂ :=
  fun p => L.graph p.1 i p.2.1 p.2.2

private def ft9iE3 (L : RawSourceOpticalLift) (i : K5Chart) : ℂ × MPt × K5Dir → ℂ :=
  fun p => ft8Eik (fun p' : MPt × K5Dir => L.graph p.1 i p'.1 p'.2) (L.auxMetric p.1 p.2.1)⁻¹
    p.2.1 p.2.2

private def ft9iFa (L : RawSourceOpticalLift) (i : K5Chart) (θ : K5Dir) (a : Fin 2) :
    ℂ × MPt → ℂ :=
  fun q => deriv (fun s : ℂ => ft9iE3 L i (q.1, (q.2, θ + s • Pi.single a 1))) 0

private theorem ft9i_ell_diff (h_part : T_holo_partial_differentiable)
    (L : RawSourceOpticalLift) (i : K5Chart)
    {D : Set (ℂ × MPt × K5Dir)} (hD : IsOpen D) (hG : DifferentiableOn ℂ (ft9iG3 L i) D)
    (w : MPt) :
    DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir =>
      fderiv ℂ (fun y' => L.graph p.1 i y' p.2.2) p.2.1 w) D := by
  refine (h_part (ℂ × MPt × K5Dir) D (ft9iG3 L i)
    (((0 : MPt →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir))) w)
    hD hG).congr fun p hp => ?_
  have he : HasFDerivAt (fun y' : MPt => ((p.1, (y', p.2.2)) : ℂ × MPt × K5Dir))
      ((0 : MPt →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] K5Dir)))
      p.2.1 :=
    (hasFDerivAt_const p.1 p.2.1).prodMk
      ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1))
  exact ft9i_fderiv_comp (ft9iG3 L i)
    (fun y' : MPt => ((p.1, (y', p.2.2)) : ℂ × MPt × K5Dir)) _ p.2.1
    (hG.differentiableAt (hD.mem_nhds hp)) he w

private theorem ft9i_gq_diff (h_part : T_holo_partial_differentiable)
    (L : RawSourceOpticalLift) (i : K5Chart)
    {D : Set (ℂ × MPt × K5Dir)} (hD : IsOpen D) (hG : DifferentiableOn ℂ (ft9iG3 L i) D)
    (u : K5Dir) :
    DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => fderiv ℂ (L.graph p.1 i p.2.1) p.2.2 u) D := by
  refine (h_part (ℂ × MPt × K5Dir) D (ft9iG3 L i)
    (((0 : K5Dir →L[ℂ] ℂ).prod ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir))) u)
    hD hG).congr fun p hp => ?_
  have he : HasFDerivAt (fun q' : K5Dir => ((p.1, (p.2.1, q')) : ℂ × MPt × K5Dir))
      ((0 : K5Dir →L[ℂ] ℂ).prod ((0 : K5Dir →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ K5Dir)))
      p.2.2 :=
    (hasFDerivAt_const p.1 p.2.2).prodMk
      ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2))
  exact ft9i_fderiv_comp (ft9iG3 L i)
    (fun q' : K5Dir => ((p.1, (p.2.1, q')) : ℂ × MPt × K5Dir)) _ p.2.2
    (hG.differentiableAt (hD.mem_nhds hp)) he u

private theorem ft9i_eik_diff (h_part : T_holo_partial_differentiable)
    (L : RawSourceOpticalLift) (i : K5Chart) {R0 r0 sθ : ℝ}
    {c : MPt} {θ : K5Dir}
    (hG : DifferentiableOn ℂ (ft9iG3 L i) (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)))
    (ha : ∀ a b : Index, DifferentiableOn ℂ (fun p : ℂ × MPt => L.auxMetric p.1 p.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hdet : ∀ p ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric p.1 p.2).det ≠ 0) :
    DifferentiableOn ℂ (ft9iE3 L i) (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) := by
  have hD : IsOpen (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hmap : Set.MapsTo (fun p : ℂ × MPt × K5Dir => (p.1, p.2.1))
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    fun p hp => Set.mk_mem_prod (Set.mem_prod.1 hp).1 (Set.mem_prod.1 (Set.mem_prod.1 hp).2).1
  have hπ : DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => (p.1, p.2.1))
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) :=
    differentiableOn_fst.prodMk differentiableOn_snd.fst
  have hA : ∀ a b, DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => L.auxMetric p.1 p.2.1 a b)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) := fun a b => (ha a b).comp hπ hmap
  have hinv := ft9i_inv_entry_diff (fun p : ℂ × MPt × K5Dir => L.auxMetric p.1 p.2.1) hA
    (fun p hp => hdet _ (hmap hp))
  have hell := fun j : Index => ft9i_ell_diff h_part L i hD hG (Pi.single j 1)
  have e : ft9iE3 L i = fun p => ∑ k : Index,
      fderiv ℂ (fun y' => L.graph p.1 i y' p.2.2) p.2.1 (Pi.single k 1) *
        ∑ j : Index, (L.auxMetric p.1 p.2.1)⁻¹ k j *
          fderiv ℂ (fun y' => L.graph p.1 i y' p.2.2) p.2.1 (Pi.single j 1) := rfl
  rw [e]
  exact DifferentiableOn.fun_sum fun k _ =>
    (hell k).mul (DifferentiableOn.fun_sum fun j _ => (hinv k j).mul (hell j))

private theorem ft9i_jet_deriv_zero
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_trunc : T_6_jet_coeff_trunc_formula)
    (M : ℕ) (F : ℂ × ℂ → ℂ) {r : ℝ} (hr : 0 < r) {U : Set ℂ}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ U))
    (h : ∀ s ∈ U, jetTrunc M (fun ε => F (ε, s)) = jetTrunc M (fun _ => (0 : ℂ)))
    {s0 : ℂ} (hs0 : s0 ∈ U) :
    jetTrunc M (fun ε => deriv (fun s => F (ε, s)) s0) = jetTrunc M (fun _ => (0 : ℂ)) := by
  obtain ⟨-, hD⟩ := h_amp ℂ U r F hU hr hF
  have hz0 : ∀ k, ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 := by
    intro k
    unfold ampTaylorCoeff
    rw [iteratedDeriv_const, ite_self, smul_zero]
  have hc0 : ∀ s ∈ U, ∀ k, k ≤ M → ampTaylorCoeff (fun ε => F (ε, s)) k = 0 := by
    intro s hs k hk
    have e1 := h_trunc M (fun ε => F (ε, s)) k
    rw [h s hs, h_trunc M (fun _ => (0 : ℂ)) k] at e1
    simp only [hk, ↓reduceIte] at e1
    rw [← e1]
    exact hz0 k
  have hc : ∀ k, k ≤ M → ampTaylorCoeff (fun ε => deriv (fun s => F (ε, s)) s0) k =
      ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k := by
    intro k hk
    have e1 := hD k 1 s0 hs0 (fun _ => 1)
    simp only [iteratedFDeriv_one_apply] at e1
    have hz : (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) =ᶠ[𝓝 s0] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds hs0) fun y hy => hc0 y hy k hk
    have e2 : deriv (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) s0 = 0 := by
      rw [hz.deriv_eq, deriv_const]
    have e1' : deriv (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) s0 =
        ampTaylorCoeff (fun ε => deriv (fun y => F (ε, y)) s0) k := e1
    rw [← e1', e2, hz0 k]
  unfold jetTrunc jetTruncPoly
  congr 1
  exact Finset.sum_congr rfl fun n hn => by
    rw [hc n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]

set_option maxHeartbeats 1000000 in
private theorem ft9_incidence_of_pointwise_eikonal_proof
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_trunc : T_6_jet_coeff_trunc_formula)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (h_hom : T_6_jet_trunc_ring_hom)
    (h_osg : T_holo_osgood)
    (h_part : T_holo_partial_differentiable)
    {M : ℕ} (L : RawSourceOpticalLift) (i : K5Chart)
    (z : P9Pt) (c : MPt) {R ρ R0 r0 sθ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hRR0 : R ≤ R0)
    (hsθ : 0 < sθ)
    (hG : DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => L.graph p.1 i p.2.1 p.2.2)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)))
    (ha : ∀ a b : Index, DifferentiableOn ℂ (fun p : ℂ × MPt => L.auxMetric p.1 p.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hdet : ∀ p ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric p.1 p.2).det ≠ 0)
    (hsym : ∀ p ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric p.1 p.2)ᵀ = L.auxMetric p.1 p.2)
    (hxA : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ))
    (hxm : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, L.rayPoint ε i z t ∈ ball c r0)
    (hvel : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v)
    (heik : ∀ y ∈ ball c r0, ∀ q ∈ ball (![z 2, z 4] : K5Dir) sθ,
      jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε y)⁻¹ y q) = jetTrunc M (fun _ => (0 : ℂ)))
    (h0 : ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z 0)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) :
    ∀ t ∈ ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m) := by
  have hD3 : IsOpen (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hD2 : IsOpen (ball (0 : ℂ) R0 ×ˢ ball c r0) := isOpen_ball.prod isOpen_ball
  have hΩ : IsOpen (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := isOpen_ball.prod isOpen_ball
  have hθm : (![z 2, z 4] : K5Dir) ∈ ball (![z 2, z 4] : K5Dir) sθ := mem_ball_self hsθ
  have hεR0 : ∀ ε ∈ ball (0 : ℂ) R, ε ∈ ball (0 : ℂ) R0 := fun ε hε => ball_subset_ball hRR0 hε
  have c0 : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
    rw [(h_hom M (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const
      analyticAt_const).2.2 0, map_zero]
  have hG' : DifferentiableOn ℂ (ft9iG3 L i)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) := hG
  have hGA : AnalyticOnNhd ℂ (ft9iG3 L i)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) :=
    h_osg (ℂ × MPt × K5Dir) _ _ hD3 hG'
  have hE := ft9i_eik_diff h_part L i hG' ha hdet
  have hxD : DifferentiableOn ℂ (fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := hxA.differentiableOn
  have hψ : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
      ((p.1, (L.rayPoint p.1 i z p.2, ![z 2, z 4])) : ℂ × MPt × K5Dir))
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) :=
    differentiableOn_fst.prodMk (hxD.prodMk (differentiableOn_const _))
  have hψm : Set.MapsTo (fun p : ℂ × ℂ =>
      ((p.1, (L.rayPoint p.1 i z p.2, ![z 2, z 4])) : ℂ × MPt × K5Dir))
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) := fun p hp =>
    Set.mk_mem_prod (hεR0 _ (Set.mem_prod.1 hp).1)
      (Set.mk_mem_prod (hxm _ (Set.mem_prod.1 hp).1 _ (Set.mem_prod.1 hp).2) hθm)
  have hgq := fun b : Fin 2 => (ft9i_gq_diff h_part L i hD3 hG' (Pi.single b 1)).comp hψ hψm
  have hg0 := hG'.comp hψ hψm
  have hA : ∀ m : Fin 5, AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      k5Jet1 (L.graph p.1 i (L.rayPoint p.1 i z p.2)) ![z 2, z 4] m)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := by
    intro m
    refine h_osg (ℂ × ℂ) _ _ hΩ ?_
    fin_cases m
    · show DifferentiableOn ℂ (fun p : ℂ × ℂ =>
          L.graph p.1 i (L.rayPoint p.1 i z p.2) ![z 2, z 4] -
            (![z 2, z 4] : K5Dir) 0 * fderiv ℂ (L.graph p.1 i (L.rayPoint p.1 i z p.2))
              ![z 2, z 4] (Pi.single 0 1)) _
      exact hg0.sub ((differentiableOn_const _).mul (hgq 0))
    · show DifferentiableOn ℂ (fun p : ℂ × ℂ =>
          fderiv ℂ (L.graph p.1 i (L.rayPoint p.1 i z p.2)) ![z 2, z 4] (Pi.single 0 1)) _
      exact hgq 0
    · show DifferentiableOn ℂ (fun _ : ℂ × ℂ => (![z 2, z 4] : K5Dir) 0) _
      exact differentiableOn_const _
    · show DifferentiableOn ℂ (fun p : ℂ × ℂ =>
          -fderiv ℂ (L.graph p.1 i (L.rayPoint p.1 i z p.2)) ![z 2, z 4] (Pi.single 1 1)) _
      exact (hgq 1).neg
    · show DifferentiableOn ℂ (fun _ : ℂ × ℂ => (![z 2, z 4] : K5Dir) 1) _
      exact differentiableOn_const _
  have hray : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ,
      DifferentiableAt ℂ (L.rayPoint ε i z) t ∧
      AnalyticAt ℂ (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.rayPoint ε i z t, ![z 2, z 4]) ∧
      (L.auxMetric ε (L.rayPoint ε i z t))ᵀ = L.auxMetric ε (L.rayPoint ε i z t) ∧
      (L.auxMetric ε (L.rayPoint ε i z t)).det ≠ 0 ∧
      ∀ v : MPt, metricPair (L.auxMetric ε (L.rayPoint ε i z t))
        (deriv (L.rayPoint ε i z) t) v =
        fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ε hε t ht
    have hp : ((ε, t) : ℂ × ℂ) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ := Set.mk_mem_prod hε ht
    have hq : ((ε, L.rayPoint ε i z t) : ℂ × MPt) ∈ ball (0 : ℂ) R0 ×ˢ ball c r0 :=
      Set.mk_mem_prod (hεR0 ε hε) (hxm ε hε t ht)
    have hd : DifferentiableAt ℂ (L.rayPoint ε i z) t :=
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2)
        (f := fun t' : ℂ => ((ε, t') : ℂ × ℂ)) (x := t) (hxA (ε, t) hp)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hgA : AnalyticAt ℂ (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.rayPoint ε i z t, ![z 2, z 4]) :=
      AnalyticAt.comp (g := ft9iG3 L i) (f := fun p : MPt × K5Dir => ((ε, p) : ℂ × MPt × K5Dir))
        (x := (L.rayPoint ε i z t, ![z 2, z 4])) (hGA _ (hψm hp))
        (analyticAt_const.prod analyticAt_id)
    exact ⟨hd, hgA, hsym _ hq, hdet _ hq, hvel ε hε t ht⟩
  have hpA : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun ε => L.rayPoint ε i z t) 0 := fun t ht =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => L.rayPoint p.1 i z p.2)
      (f := fun ε : ℂ => ((ε, t) : ℂ × ℂ)) (x := 0)
      (hxA (0, t) (Set.mk_mem_prod (mem_ball_self hR) ht)) (analyticAt_id.prod analyticAt_const)
  have hθ2 : Set.MapsTo (fun q : ℂ × MPt => ((q.1, (q.2, ![z 2, z 4])) : ℂ × MPt × K5Dir))
      (ball (0 : ℂ) R0 ×ˢ ball c r0)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) := fun q hq =>
    Set.mk_mem_prod (Set.mem_prod.1 hq).1 (Set.mk_mem_prod (Set.mem_prod.1 hq).2 hθm)
  have hθ2d : DifferentiableOn ℂ
      (fun q : ℂ × MPt => ((q.1, (q.2, ![z 2, z 4])) : ℂ × MPt × K5Dir))
      (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    differentiableOn_fst.prodMk (differentiableOn_snd.prodMk (differentiableOn_const _))
  have hx0m : ∀ t ∈ ball (0 : ℂ) ρ,
      ((0, L.rayPoint 0 i z t) : ℂ × MPt) ∈ ball (0 : ℂ) R0 ×ˢ ball c r0 := fun t ht =>
    Set.mk_mem_prod (hεR0 0 (mem_ball_self hR)) (hxm 0 (mem_ball_self hR) t ht)
  have hF2 : AnalyticOnNhd ℂ (fun q : ℂ × MPt => ft9iE3 L i (q.1, (q.2, ![z 2, z 4])))
      (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    h_osg (ℂ × MPt) _ _ hD2 (hE.comp hθ2d hθ2)
  have hE0 : ∀ t ∈ ball (0 : ℂ) ρ,
      AnalyticAt ℂ (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4]) 0 ∧
      jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t) ![z 2, z 4]) =
        jetTrunc M (fun _ => (0 : ℂ)) := by
    intro t ht
    have hjet : ∀ᶠ y in 𝓝 (L.rayPoint 0 i z t),
        jetTrunc M (fun ε => ft9iE3 L i (ε, (y, ![z 2, z 4]))) = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (hxm 0 (mem_ball_self hR) t ht)] with y hy
      exact (heik y hy _ hθm).trans c0
    have hJ := ft8_jet_along_proof h_jvf h_cong h_hom M
      (fun q : ℂ × MPt => ft9iE3 L i (q.1, (q.2, ![z 2, z 4])))
      (fun ε => L.rayPoint ε i z t) (hF2 _ (hx0m t ht)) (hpA t ht) hjet
    exact ⟨AnalyticAt.comp (g := fun q : ℂ × MPt => ft9iE3 L i (q.1, (q.2, ![z 2, z 4])))
      (f := fun ε : ℂ => ((ε, L.rayPoint ε i z t) : ℂ × MPt)) (x := 0) (hF2 _ (hx0m t ht))
      (analyticAt_id.prod (hpA t ht)), hJ.trans c0.symm⟩
  have hEd : ∀ t ∈ ball (0 : ℂ) ρ, ∀ a : Fin 2,
      AnalyticAt ℂ (fun ε => deriv (fun s : ℂ => ft8Eik
        (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
        (![z 2, z 4] + s • Pi.single a 1)) 0) 0 ∧
      jetTrunc M (fun ε => deriv (fun s : ℂ => ft8Eik
        (fun p : MPt × K5Dir => L.graph ε i p.1 p.2)
        (L.auxMetric ε (L.rayPoint ε i z t))⁻¹ (L.rayPoint ε i z t)
        (![z 2, z 4] + s • Pi.single a 1)) 0) = jetTrunc M (fun _ => (0 : ℂ)) := by
    intro t ht a
    have hea : ‖(Pi.single a (1 : ℂ) : K5Dir)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    have hsm : ∀ s ∈ ball (0 : ℂ) sθ,
        (![z 2, z 4] + s • Pi.single a 1 : K5Dir) ∈ ball (![z 2, z 4] : K5Dir) sθ := by
      intro s hs
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hea, mul_one]
      exact mem_ball_zero_iff.1 hs
    have e0 : ∀ q : ℂ × MPt, ((q.1, (q.2, ![z 2, z 4] + (0 : ℂ) • Pi.single a 1)) :
        ℂ × MPt × K5Dir) = (q.1, (q.2, ![z 2, z 4])) := fun q => by rw [zero_smul, add_zero]
    have key : ∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0,
        deriv (fun s : ℂ => ft9iE3 L i (q.1, (q.2, ![z 2, z 4] + s • Pi.single a 1))) 0 =
        fderiv ℂ (ft9iE3 L i) (q.1, (q.2, ![z 2, z 4]))
          (((0 : ℂ →L[ℂ] ℂ).prod ((0 : ℂ →L[ℂ] MPt).prod
            ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single a 1 : K5Dir)))) 1) := by
      intro q hq
      have he : HasFDerivAt (fun s : ℂ =>
          ((q.1, (q.2, ![z 2, z 4] + s • Pi.single a 1)) : ℂ × MPt × K5Dir))
          ((0 : ℂ →L[ℂ] ℂ).prod ((0 : ℂ →L[ℂ] MPt).prod
            ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single a 1 : K5Dir)))) 0 :=
        (hasFDerivAt_const q.1 0).prodMk ((hasFDerivAt_const q.2 0).prodMk
          (((hasFDerivAt_id (0 : ℂ)).smul_const (Pi.single a 1 : K5Dir)).const_add
            ![z 2, z 4]))
      have hdiff : DifferentiableAt ℂ (ft9iE3 L i)
          ((q.1, (q.2, ![z 2, z 4] + (0 : ℂ) • Pi.single a 1)) : ℂ × MPt × K5Dir) := by
        rw [e0 q]
        exact hE.differentiableAt (hD3.mem_nhds (hθ2 hq))
      have h1 := ft9i_fderiv_comp (ft9iE3 L i) (fun s : ℂ =>
          ((q.1, (q.2, ![z 2, z 4] + s • Pi.single a 1)) : ℂ × MPt × K5Dir)) _ 0 hdiff he 1
      exact h1.trans (congrArg (fun P : ℂ × MPt × K5Dir => fderiv ℂ (ft9iE3 L i) P
        (((0 : ℂ →L[ℂ] ℂ).prod ((0 : ℂ →L[ℂ] MPt).prod
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single a 1 : K5Dir)))) 1)) (e0 q))
    have hFa : AnalyticOnNhd ℂ (ft9iFa L i ![z 2, z 4] a)
        (ball (0 : ℂ) R0 ×ˢ ball c r0) := by
      refine h_osg (ℂ × MPt) _ _ hD2 ?_
      refine (((h_part (ℂ × MPt × K5Dir) _ (ft9iE3 L i)
        (((0 : ℂ →L[ℂ] ℂ).prod ((0 : ℂ →L[ℂ] MPt).prod
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single a 1 : K5Dir)))) 1)
        hD3 hE).comp hθ2d hθ2)).congr fun q hq => key q hq
    have hjet : ∀ᶠ y in 𝓝 (L.rayPoint 0 i z t),
        jetTrunc M (fun ε => ft9iFa L i ![z 2, z 4] a (ε, y)) = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (hxm 0 (mem_ball_self hR) t ht)] with y hy
      show jetTrunc M (fun ε =>
        deriv (fun s : ℂ => ft9iE3 L i (ε, (y, ![z 2, z 4] + s • Pi.single a 1))) 0) = 0
      have hmapS : Set.MapsTo (fun p : ℂ × ℂ =>
          ((p.1, (y, ![z 2, z 4] + p.2 • Pi.single a 1)) : ℂ × MPt × K5Dir))
          (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) sθ)
          (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) := fun p hp =>
        Set.mk_mem_prod (Set.mem_prod.1 hp).1 (Set.mk_mem_prod hy (hsm _ (Set.mem_prod.1 hp).2))
      have hdS : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
          ((p.1, (y, ![z 2, z 4] + p.2 • Pi.single a 1)) : ℂ × MPt × K5Dir))
          (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) sθ) :=
        differentiableOn_fst.prodMk ((differentiableOn_const y).prodMk
          ((differentiableOn_snd.smul_const (Pi.single a 1 : K5Dir)).const_add ![z 2, z 4]))
      have hFS : AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
          ft9iE3 L i (p.1, (y, ![z 2, z 4] + p.2 • Pi.single a 1)))
          (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) sθ) :=
        h_osg (ℂ × ℂ) _ _ (isOpen_ball.prod isOpen_ball) (hE.comp hdS hmapS)
      have hR0 : 0 < R0 := lt_of_lt_of_le hR hRR0
      exact (ft9i_jet_deriv_zero h_amp h_trunc M (fun p : ℂ × ℂ =>
          ft9iE3 L i (p.1, (y, ![z 2, z 4] + p.2 • Pi.single a 1))) hR0 isOpen_ball hFS
        (fun s hs => heik y hy (![z 2, z 4] + s • Pi.single a 1) (hsm s hs))
        (mem_ball_self hsθ)).trans c0
    have hJ : jetTrunc M (fun ε => ft9iFa L i ![z 2, z 4] a (ε, L.rayPoint ε i z t)) = 0 :=
      ft8_jet_along_proof h_jvf h_cong h_hom M (ft9iFa L i ![z 2, z 4] a)
        (fun ε => L.rayPoint ε i z t) (hFa _ (hx0m t ht)) (hpA t ht) hjet
    have hAn : AnalyticAt ℂ (fun ε => ft9iFa L i ![z 2, z 4] a (ε, L.rayPoint ε i z t)) 0 :=
      AnalyticAt.comp (g := ft9iFa L i ![z 2, z 4] a)
        (f := fun ε : ℂ => ((ε, L.rayPoint ε i z t) : ℂ × MPt)) (x := 0) (hFa _ (hx0m t ht))
        (analyticAt_id.prod (hpA t ht))
    exact ⟨hAn, hJ.trans c0.symm⟩
  exact ft8_incidence_of_eikonal_proof h_amp h_trunc h_hom L i z hR hρ hA hray hE0 hEd h0

theorem S_5_ft8_eikonal_incidence_v1_v1
    (h_jvf : T_6_2_jet_vanishing_factor)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_trunc : T_6_jet_coeff_trunc_formula)
    (h_cong : T_6_jet_trunc_eq_iff_congruent)
    (h_hom : T_6_jet_trunc_ring_hom)
    (h_osg : T_holo_osgood)
    (h_part : T_holo_partial_differentiable) :
    T_5_ft8_eikonal_incidence_v1 :=
  ⟨ft8_rayClauses_of_hyp_proof,
   ft8_jet_along_proof h_jvf h_cong h_hom,
   ft9_incidence_of_pointwise_eikonal_proof h_jvf h_amp h_trunc h_cong h_hom h_osg h_part⟩

end ProjectiveTwistorEinsteinGerms.Cards
