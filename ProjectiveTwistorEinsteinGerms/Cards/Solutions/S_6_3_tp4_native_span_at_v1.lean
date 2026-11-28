module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_span_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tp4_p1Same_symm {a a' : Bool} {u u' : ℂ} (h : P1Same a u a' u') : P1Same a' u' a u := by
  rcases h with ⟨hab, huu⟩ | ⟨hab, hu0, hu'⟩
  · exact Or.inl ⟨hab.symm, huu.symm⟩
  · refine Or.inr ⟨Ne.symm hab, ?_, ?_⟩
    · rw [hu']
      exact inv_ne_zero hu0
    · rw [hu', inv_inv]

private theorem tp4_p1p1Same_symm {a b a' b' : Bool} {u u' : ℂ × ℂ} (h : P1P1Same a b u a' b' u') :
    P1P1Same a' b' u' a b u :=
  ⟨tp4_p1Same_symm h.1, tp4_p1Same_symm h.2⟩

private theorem tp4_p1Conv_differentiableAt {a a' : Bool} {u u' : ℂ} (h : P1Same a u a' u') :
    DifferentiableAt ℂ (tr3P1Conv a a') u := by
  rcases h with ⟨hab, -⟩ | ⟨hab, hu0, -⟩
  · have hc : tr3P1Conv a a' = fun y => y := by
      funext y
      simp [tr3P1Conv, hab]
    rw [hc]
    exact differentiableAt_id
  · have hc : tr3P1Conv a a' = fun y => y⁻¹ := by
      funext y
      simp [tr3P1Conv, hab]
    rw [hc]
    exact differentiableAt_inv hu0

private theorem tp4_conv_differentiableAt {a b a' b' : Bool} {u u' : ℂ × ℂ}
    (h : P1P1Same a b u a' b' u') : DifferentiableAt ℂ (tr3Conv a b a' b') u := by
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => tr3P1Conv a a' p.1) u :=
    DifferentiableAt.comp (x := u) (tp4_p1Conv_differentiableAt h.1) differentiableAt_fst
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => tr3P1Conv b b' p.2) u :=
    DifferentiableAt.comp (x := u) (tp4_p1Conv_differentiableAt h.2) differentiableAt_snd
  exact h1.prodMk h2

private theorem tp4AtlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q)
    (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨-, -, -, -, -, -, cocycle, -⟩ := h
  obtain ⟨hp, hq⟩ := hpq
  obtain ⟨hq', hr⟩ := hqr
  have hmem : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by
    rw [hq]
    exact hq'
  obtain ⟨hpr, heq⟩ := cocycle p.1 q.1 r.1 p.2 hp hmem
  refine ⟨hpr, ?_⟩
  rw [← heq, hq, hr]

/-- The graph clause of the normalization at one point. -/
private theorem tp4GraphClause {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart}
    (hN : IsLaunchChartNormalization P D Y phys S) (i : K5Chart) {x : MPt}
    (hx : x ∈ Metric.ball (0 : MPt) D.pointRadius) {q : K5Dir}
    (hq : ‖q‖ < D.directionRadius) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      AtlasSame O φ (Q x i.2 i.1 (generationLaunchLabel Y i x q))
        (i, k5Jet1 (fun q' => Y (.graph i) (x, q')) q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, _, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨-, -, hball⟩ := hN
  obtain ⟨-, hsame, -, -, -, -, hmodel⟩ := (hball x hx).2.2.2.2 i q hq
  exact ⟨hsame.1, hsame.2.trans hmodel⟩

/-- A vector of `K5Dir` in the standard basis. -/
private theorem tp4_k5Dir_basis (s : K5Dir) :
    s = s 0 • (Pi.single 0 1 : K5Dir) + s 1 • (Pi.single 1 1 : K5Dir) := by
  funext k
  fin_cases k <;> simp

/-- **Native span at one point.** -/
private theorem tp4_native_span_at (tr3_p1p1Same_conv : T_6_3_tr3_p1p1_same_conv) (col : T_5_3_native_optical_column)
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {phys S : RayTuple K5Chart}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (i : K5Chart) {x₁ : MPt} (hx₁ : x₁ ∈ Metric.ball (0 : MPt) D.pointRadius) {q : K5Dir}
    (hq : ‖q‖ < D.directionRadius) {z : P9Pt}
    (hOn : z = k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q)
    (hf : AnalyticAt ℂ (fun q' => Y (.graph i) (x₁, q')) q)
    (hℓ : DifferentiableAt ℂ (fun q' => generationLaunchLabel Y i x₁ q') q) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      IsSkyChartCompatible O φ (Q x₁) →
      ∀ (A B : Bool) (w₁ : ℂ × ℂ), P1P1Same A B w₁ i.2 i.1 (generationLaunchLabel Y i x₁ q) →
      ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
        fderiv ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁ t =
          ∑ k, c k • (nativeOpticalE z k +
            ∑ l, nativeAngleHessian (fun q' => Y (.graph i) (x₁, q')) q k l • nativeOpticalF z l) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, _, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  intro hcompat A B w₁ hP t
  have hPs : P1P1Same i.2 i.1 (generationLaunchLabel Y i x₁ q) A B w₁ := tp4_p1p1Same_symm hP
  obtain ⟨hcw, -, hcev⟩ := tr3_p1p1Same_conv hPs
  have hconvd := tp4_conv_differentiableAt hPs
  have hgd : DifferentiableAt ℂ
      (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q :=
    DifferentiableAt.comp (x := q) hconvd hℓ
  have hqn : ∀ᶠ q' in 𝓝 q, ‖q'‖ < D.directionRadius :=
    (continuous_norm.tendsto q).eventually (eventually_lt_nhds hq)
  have hev : (fun q' => atlasCoord φ
      (Q x₁ A B (tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q'))) i) =ᶠ[𝓝 q]
      k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) := by
    filter_upwards [hℓ.continuousAt.tendsto.eventually hcev, hqn] with q' h1 h2
    have hs1 : AtlasSame O φ (Q x₁ A B (tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')))
        (Q x₁ i.2 i.1 (generationLaunchLabel Y i x₁ q')) :=
      hcompat _ _ _ _ _ _ (tp4_p1p1Same_symm h1)
    have hgr : AtlasSame O φ (Q x₁ i.2 i.1 (generationLaunchLabel Y i x₁ q'))
        (i, k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) q') := tp4GraphClause hN i hx₁ h2
    exact (tp4AtlasSame_trans hAtlas hs1 hgr).2
  by_cases hΦ : DifferentiableAt ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁
  swap
  · refine ⟨0, ?_⟩
    rw [fderiv_zero_of_not_differentiableAt hΦ]
    simp
  have hΦg : DifferentiableAt ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i)
      (tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q)) := by
    rw [hcw]
    exact hΦ
  have hcomp : HasFDerivAt (fun q' => atlasCoord φ
      (Q x₁ A B (tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q'))) i)
      ((fderiv ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁).comp
        (fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q)) q := by
    have h := HasFDerivAt.comp (x := q) hΦg.hasFDerivAt hgd.hasFDerivAt
    rw [hcw] at h
    exact h
  have hJ : fderiv ℂ (k5Jet1 (fun q'' => Y (.graph i) (x₁, q''))) q =
      (fderiv ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁).comp
        (fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q) :=
    (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  -- the angular coordinates
  have hcoord : ∀ (m : Fin 5) (a : Fin 2), (∀ q' : K5Dir,
      k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) q' m = q' a) →
      ∀ s : K5Dir, (fderiv ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁)
        ((fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q) s) m =
        s a := by
    intro m a hma s
    have h1 : HasFDerivAt (fun q' => atlasCoord φ
        (Q x₁ A B (tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q'))) i m)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).comp
          ((fderiv ℂ (fun w' => atlasCoord φ (Q x₁ A B w') i) w₁).comp
            (fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q))) q :=
      HasFDerivAt.comp (x := q)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).hasFDerivAt hcomp
    have h2 : HasFDerivAt (fun q' : K5Dir => q' a)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).hasFDerivAt
    have hev2 : (fun q' => atlasCoord φ
        (Q x₁ A B (tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q'))) i m) =ᶠ[𝓝 q]
        fun q' : K5Dir => q' a := by
      filter_upwards [hev] with q' h
      rw [h]
      exact hma q'
    have h3 := congrArg (fun L : K5Dir →L[ℂ] ℂ => L s)
      (h1.unique (h2.congr_of_eventuallyEq hev2))
    exact h3
  have hinj : Function.Injective
      (fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have e0 : s 0 = 0 := by simpa [hs] using (hcoord 2 0 (fun _ => rfl) s).symm
    have e1 : s 1 = 0 := by simpa [hs] using (hcoord 4 1 (fun _ => rfl) s).symm
    funext k
    fin_cases k
    · exact e0
    · exact e1
  have hrank : Module.finrank ℂ K5Dir = Module.finrank ℂ (ℂ × ℂ) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective
      (fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B (generationLaunchLabel Y i x₁ q')) q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := ((fderiv ℂ (fun q' => tr3Conv i.2 i.1 A B
        (generationLaunchLabel Y i x₁ q')) q : K5Dir →L[ℂ] ℂ × ℂ) : K5Dir →ₗ[ℂ] ℂ × ℂ))).mp hinj
  obtain ⟨s, hs⟩ := hsurj t
  refine ⟨s, ?_⟩
  have hcol := col (fun q' => Y (.graph i) (x₁, q')) q z hf hOn.symm
  have hJs := congrArg (fun L : K5Dir →L[ℂ] P9Pt => L s) hJ
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hJs
  have hJs' : fderiv ℂ (k5Jet1 (fun q'' => Y (.graph i) (x₁, q''))) q s =
      s 0 • fderiv ℂ (k5Jet1 (fun q'' => Y (.graph i) (x₁, q''))) q (Pi.single 0 1) +
        s 1 • fderiv ℂ (k5Jet1 (fun q'' => Y (.graph i) (x₁, q''))) q (Pi.single 1 1) := by
    conv_lhs => rw [tp4_k5Dir_basis s]
    rw [map_add, map_smul, map_smul]
  rw [← hs, ← hJs, hJs', hcol 0, hcol 1]
  simp only [Fin.sum_univ_two]

/-- The card `T_6_3_tp4_native_span_at`. -/
theorem S_6_3_tp4_native_span_at_v1
    (h1 : T_6_3_tr3_p1p1_same_conv)
    (h2 : T_5_3_native_optical_column) :
    T_6_3_tp4_native_span_at := by
  unfold T_6_3_tp4_native_span_at
  intro P D Y phys S hN hG i x₁ hx₁ q hq z hOn hf hℓ
  exact @tp4_native_span_at h1 h2 P D Y phys S hN hG i x₁ hx₁ q hq z hOn hf hℓ

end ProjectiveTwistorEinsteinGerms.Cards
