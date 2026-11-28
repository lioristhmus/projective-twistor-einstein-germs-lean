module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_interchart_multiplier_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

private theorem generationHilbertSign_ne_zero (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

/-- On the actual normalized overlap, the stored contact multiplier is the
evaluation of the pullback of the fixed form on the first coordinate vector.
Both the physical hit and the destination Moser image come from this overlap. -/
private theorem storedInterchartMultiplier_readout (hilbert : T_4_2_hilbert_transition)
    (P : GenerationPresentation) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    {ρ R K T : ℝ} (flow : IsHitFlowData g F γ ρ R K T)
    (transition : IsHitTransition F γ T R P.physicalChart
      (hitTransition F γ T R P.physicalChart))
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (moser : IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y)
    (chart : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (geom : IsStoredRayGeometry D Y S) (i j : K5Chart) (z : P9Pt)
    (near : ∀ᶠ u in 𝓝 z,
      u ∈ S.2.1 i j ∧ u ∈ bufferedConjugatedOverlap D Y (generationRayTupleWithFrame P Λ g F γ A R T) i j) :
    let phys := hitTransition F γ T R P.physicalChart i j
    let Mi := storedMoser Y i false
    let Mj := storedMoser Y j false
    let φ := S.2.2.1 i j
    DifferentiableAt ℂ Mi z → DifferentiableAt ℂ phys (Mi z) → DifferentiableAt ℂ Mj (φ z) →
    let e₀ : P9Pt := Pi.single 0 1
    Y (.multiplier i j false) z =
      k5AlphaCLM (storedPoint Y i j z) (fderiv ℂ (storedPoint Y i j) z e₀) ∧
    Y (.multiplier i j false) z * Y (.multiplier i j true) z = 1 := by
  rcases S with ⟨U,O,φs,α,c,Q,G,H,I,V,W⟩
  intro phys Mi Mj φ dMi dphys dMj e₀
  obtain ⟨Ueq,_,_,_,_,_,_,atlas,_,reads⟩ := geom
  have atZ := near.self_of_nhds
  have dφ : DifferentiableAt ℂ φ z :=
    (atlas.2.2.2.1 i j z atZ.1).differentiableAt ((atlas.2.1 i j).1.mem_nhds atZ.1)
  obtain ⟨_,_,laws⟩ := moser
  have zChart : z ∈ D.chart i := atZ.2.1
  have destChart : φ z ∈ D.chart j := Ueq ▸ (atlas.2.1 j i).2 (atlas.2.2.2.2.1 i j atZ.1)
  have agreement : (fun u => Mj (φ u)) =ᶠ[𝓝 z] fun u => phys (Mi u) := by
    filter_upwards [near] with u hu
    obtain ⟨v,hv,hvEq⟩ := hu.2.2.2.2
    have conj := (chart.2.1 i j u hu.1).2.2.1
    change φ u = storedMoser Y j true (phys (Mi u)) at conj
    change Mj v = phys (Mi u) at hvEq
    rw [conj,← hvEq,show storedMoser Y j true (Mj v) = v from (laws j v hv).2.2.1]
  have endpoint : Mj (φ z) = phys (Mi z) := agreement.self_of_nhds
  have sameDeriv (v : P9Pt) :
      fderiv ℂ Mj (φ z) (fderiv ℂ φ z v) = fderiv ℂ phys (Mi z) (fderiv ℂ Mi z v) := by
    have left := (dMj.hasFDerivAt.comp z dφ.hasFDerivAt).fderiv
    have right := (dphys.hasFDerivAt.comp z dMi.hasFDerivAt).fderiv
    have eq := left.symm.trans ((agreement.fderiv_eq (𝕜 := ℂ)).trans right)
    exact congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) eq
  let si := generationHilbertFrameSign i
  let sj := generationHilbertFrameSign j
  let mi := Y (.moserMultiplier i false) z
  let mj := Y (.moserMultiplier j false) (φ z)
  let invj := Y (.moserMultiplier j true) (φ z)
  let cphys := hitContactScale F γ T P.physicalChart (hitTransition F γ T R P.physicalChart) i j (Mi z)
  let αphys := hilbertForm g F P.physicalChart
  have physicalPull (v : P9Pt) :
      αphys j (phys (Mi z)) (fderiv ℂ phys (Mi z) v) = cphys * αphys i (Mi z) v :=
    (hilbert g F γ ρ R K T R T K5Chart P.physicalChart (hitTransition F γ T R P.physicalChart)
      flow flow.1 le_rfl flow.2.1 le_rfl transition i j).2 (Mi z) atZ.2.2.1 v
  have mul : mj * invj = 1 := (laws j (φ z) destChart).2.2.2.2.1
  have cRead : c i j z = sj / si * cphys * mi * invj := (chart.2.1 i j z atZ.1).2.2.2
  have pull (v : P9Pt) : k5AlphaCLM (φ z) (fderiv ℂ φ z v) = c i j z * k5AlphaCLM z v := by
    have mI : si * αphys i (Mi z) (fderiv ℂ Mi z v) = mi * k5AlphaCLM z v :=
      (laws i z zChart).2.2.2.1 v
    have mJ : sj * αphys j (Mj (φ z)) (fderiv ℂ Mj (φ z) (fderiv ℂ φ z v)) =
        mj * k5AlphaCLM (φ z) (fderiv ℂ φ z v) :=
      (laws j (φ z) destChart).2.2.2.1 (fderiv ℂ φ z v)
    have readI : αphys i (Mi z) (fderiv ℂ Mi z v) = (mi * k5AlphaCLM z v) / si :=
      (eq_div_iff (generationHilbertSign_ne_zero i)).mpr ((mul_comm _ _).trans mI)
    calc
      _ = invj * (mj * k5AlphaCLM (φ z) (fderiv ℂ φ z v)) := by
        rw [← mul_assoc,mul_comm invj mj,mul,one_mul]
      _ = invj * (sj * (cphys * αphys i (Mi z) (fderiv ℂ Mi z v))) := by
        rw [← mJ,endpoint,sameDeriv v,physicalPull (fderiv ℂ Mi z v)]
      _ = c i j z * k5AlphaCLM z v := by
        rw [readI,cRead]
        simp only [div_eq_mul_inv]
        ring
  have eqs : φ =ᶠ[𝓝 z] storedPoint Y i j :=
    near.mono fun u hu => (reads i j u hu.1).1
  have ev : k5AlphaCLM z e₀ = 1 := by simp [k5AlphaCLM,e₀]
  have hp := pull e₀
  rw [ev,mul_one,eqs.self_of_nhds,eqs.fderiv_eq (𝕜 := ℂ),(reads i j z atZ.1).2.1] at hp
  exact ⟨hp.symm,(reads i j z atZ.1).2.2.1⟩

/-- The card `T_6_3_stored_interchart_multiplier_readout`. -/
theorem S_6_3_stored_interchart_multiplier_readout_v1
    (h1 : T_4_2_hilbert_transition) :
    T_6_3_stored_interchart_multiplier_readout := by
  unfold T_6_3_stored_interchart_multiplier_readout
  intro P Λ g F γ A ρ R K T flow transition D Y S moser chart geom i j z near
  exact @storedInterchartMultiplier_readout h1 P Λ g F γ A ρ R K T flow transition D Y S moser chart geom i j z near

end ProjectiveTwistorEinsteinGerms.Cards
