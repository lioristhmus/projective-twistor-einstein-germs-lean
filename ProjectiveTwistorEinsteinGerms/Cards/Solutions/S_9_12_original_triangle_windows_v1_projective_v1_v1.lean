module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_triangle_windows_v1_projective_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_original_double_parent_joint_inverse_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_operator_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- One open neighborhood of the same original incidence value supports
every designated triple and quadruple, with the fixed first chart. The
indices belong to one simultaneous tuple, not separately chosen cover
labels. The parametric incidence must actually remain in a common guard
of its given fibre domains. -/
private def T_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (i : ι) {N : ℕ} (j : Fin N → ι) (b c : Bool) (u₀ : H1PassivePointV1 k × (ℂ × ℂ)),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let sky (u : H1PassivePointV1 k × (ℂ × ℂ)) := (Q u.1.1).Q u.1.2 b c u.2
    let lift (u : H1PassivePointV1 k × (ℂ × ℂ)) :=
      (u.1.1, atlasCoord (Q u.1.1).phiY (sky u) i)
    ∀ W : H1PassiveParameterV1 k → Set MPt,
      (∀ p ∈ F.param, ∀ x ∈ W p, ∀ (b c : Bool) (z : ℂ × ℂ),
        ∀ i j k : ι, AtlasInChart (Q p).OY ((Q p).Q x b c z) i →
          AtlasInChart (Q p).OY ((Q p).Q x b c z) j →
          AtlasInChart (Q p).OY ((Q p).Q x b c z) k →
          f1ContactToPhase (atlasCoord (Q p).phiY ((Q p).Q x b c z) i) 1 ∈ (Q p).O3Op i j k) →
      (∀ p ∈ F.param, ∀ x ∈ W p, ∀ (b c : Bool) (z : ℂ × ℂ),
        ∀ i j k l : ι, AtlasInChart (Q p).OY ((Q p).Q x b c z) i →
          AtlasInChart (Q p).OY ((Q p).Q x b c z) j →
          AtlasInChart (Q p).OY ((Q p).Q x b c z) k →
          AtlasInChart (Q p).OY ((Q p).Q x b c z) l →
          f1ContactToPhase (atlasCoord (Q p).phiY ((Q p).Q x b c z) i) 1 ∈ (Q p).O4Op i j k l) →
      (∀ᶠ u in 𝓝 u₀, u.1.1 ∈ F.param ∧ u.1.2 ∈ W u.1.1 ∧
        AtlasInChart (Q u.1.1).OY (sky u) i ∧
        ∀ k, AtlasInChart (Q u.1.1).OY (sky u) (j k)) →
      AnalyticAt ℂ lift u₀ →
      Function.Surjective (fderiv ℂ
        (fun v : MPt × (ℂ × ℂ) => (lift ((u₀.1.1,v.1),v.2)).2) (u₀.1.2,u₀.2)) →
        lift u₀ ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
          u.1 ∈ F.param ∧
          (∀ a b, f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op i (j a) (j b)) ∧
          (∀ a b c, f1ContactToPhase u.2 1 ∈ (Q u.1).O4Op i (j a) (j b) (j c))}
end

-- Proof adapted from S_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma incidenceRelativeDifferential_surjective
    {B X Y Z : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (g : ((B × X) × Y) → Z) (u : (B × X) × Y)
    {A : ((B × X) × Y) →L[ℂ] (B × Z)}
    (hA : HasFDerivAt (fun v => (v.1.1, g v)) A u)
    (hf : Function.Surjective (fderiv ℂ (fun v : X × Y => g ((u.1.1,v.1),v.2)) (u.1.2,u.2))) :
    Function.Surjective A := by
  let E : (X × Y) →L[ℂ] ((B × X) × Y) :=
    ((0 : (X × Y) →L[ℂ] B).prod (ContinuousLinearMap.fst ℂ X Y)).prod
      (ContinuousLinearMap.snd ℂ X Y)
  have hParam0 : HasFDerivAt (fun v : (B × X) × Y => v.1.1)
      ((ContinuousLinearMap.fst ℂ B X).comp (ContinuousLinearMap.fst ℂ (B × X) Y)) u :=
    (hasFDerivAt_fst (𝕜 := ℂ) (p := u)).fst
  have hParam : ∀ v, (A v).1 = v.1.1 := by
    intro v
    have hEq := hA.fst.unique hParam0
    exact congrArg (fun F : ((B × X) × Y) →L[ℂ] B => F v) hEq
  have hInc : HasFDerivAt (fun v : X × Y => ((u.1.1,v.1),v.2)) E (u.1.2,u.2) :=
    ((hasFDerivAt_const u.1.1 (u.1.2,u.2)).prodMk
      (hasFDerivAt_fst (𝕜 := ℂ) (p := (u.1.2,u.2)))).prodMk
        (hasFDerivAt_snd (𝕜 := ℂ) (p := (u.1.2,u.2)))
  have hFibre : ∀ v : X × Y,
      (A (E v)).2 = fderiv ℂ (fun w : X × Y => g ((u.1.1,w.1),w.2)) (u.1.2,u.2) v := by
    intro v
    have hComp := hA.snd.comp (u.1.2,u.2) hInc
    exact congrArg (fun F : (X × Y) →L[ℂ] Z => F v) hComp.fderiv.symm
  intro w
  let v₀ : (B × X) × Y := ((w.1,0),0)
  obtain ⟨v,hv⟩ := hf (w.2 - (A v₀).2)
  refine ⟨v₀ + E v, ?_⟩
  rw [map_add]
  apply Prod.ext
  · change (A v₀).1 + (A (E v)).1 = w.1
    simp only [hParam]
    change w.1 + 0 = w.1
    exact add_zero _
  · change (A v₀).2 + (A (E v)).2 = w.2
    rw [hFibre, hv, add_comm, sub_add_cancel]

private theorem S_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_projective_v1_v1 :
    T_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_projective_v1 := by
  intro k ι V E U C α β iι iV iE iU iC iα iβ a Tin R D L O sites F i N j b c u₀
  dsimp only
  intro W hW3 hW4 hStay hAn hFibre
  have hA := hAn.hasStrictFDerivAt
  have hSurj := incidenceRelativeDifferential_surjective _ u₀ hA.hasFDerivAt hFibre
  apply mem_interior_iff_mem_nhds.mpr
  rw [← hA.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hSurj)]
  apply Filter.mem_map.2
  filter_upwards [hStay] with u hu
  refine ⟨hu.1, ?_, ?_⟩
  · intro a d
    exact hW3 u.1.1 hu.1 u.1.2 hu.2.1 b c u.2 i (j a) (j d)
      hu.2.2.1 (hu.2.2.2 a) (hu.2.2.2 d)
  · intro a d e
    exact hW4 u.1.1 hu.1 u.1.2 hu.2.1 b c u.2 i (j a) (j d) (j e)
      hu.2.2.1 (hu.2.2.2 a) (hu.2.2.2 d) (hu.2.2.2 e)


end ProjectiveStep0
end

-- Proof adapted from S_9_12_original_triangle_windows_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Conic lifts as in the literal-triple cylinder argument.
private theorem tw912_reconstruct {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem tw912_lift_scale (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem tw912_project_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem tw912_project_an (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem tw912_cone_open {B : Set P9Pt} (hB : IsOpen B) :
    IsOpen (h4RelDoubleConeV1 B) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((tw912_project_an q hq.1).continuousAt.eventually (hB.mem_nhds hq.2))

private theorem tw912_cone_conic (B : Set P9Pt) : f1IsConic (h4RelDoubleConeV1 B) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (tw912_project_scale q c hc).symm ▸ hq.2⟩

private theorem tw912_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem tw912_scale (φ : P9Pt → P9Pt) (f : P9Pt → ℂ) (q : F1PhasePt)
    (c : ℂ) (hc : c ≠ 0) :
    f1ContactSymplect φ f (q.1, c • q.2) =
      ((f1ContactSymplect φ f q).1, c • (f1ContactSymplect φ f q).2) := by
  simp only [f1ContactSymplect, tw912_project_scale q c hc, Pi.smul_apply, smul_eq_mul,
    tw912_lift_scale]
  congr 1
  ring

private theorem tw912_classical {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 Λ O) (i j l : ι) (q : F1PhasePt)
    (hq : q ∈ O.O3Op i j l) :
    f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
      f1ContactSymplect (O.phiY i l) (O.cY i l) q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  let y := f1PhaseToContact q
  let t := (O.cY i j y)⁻¹ * q.2 0
  have hy : y ∈ O.OY i j := (h.2.2.2.2.2.1 i j).1 ((h.1.2.2.1 i j l).2.2.1 hq)
  have hq' := h.2.2.2.2.2.2.1 i j l hq
  have ht : t ≠ 0 := (h.2.2.2.2.1 j).1 ((h.1.2.1 j l).2.2 hq')
  have hz : O.phiY i j y ∈ O.OY j l := by
    have hz' : f1PhaseToContact (f1ContactToPhase (O.phiY i j y) t) ∈ O.OY j l :=
      (h.2.2.2.2.2.1 j l).1 hq'
    rwa [tw912_project _ ht] at hz'
  have hMul := hC.1.2.2 i j l y hy hz
  have hCo := (hA.2.2.2.2.2.2.1 i j l y hy hz).2
  change f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactToPhase (O.phiY i j y) t) =
    f1ContactToPhase (O.phiY i l y) ((O.cY i l y)⁻¹ * q.2 0)
  have hslot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [f1ContactSymplect,tw912_project _ ht,hCo,hslot,← hMul]
  dsimp only [t]
  rw [mul_inv, mul_assoc]

-- Identify an actual normalized action by its local inverse coordinate
-- test, as in the comparison proof. Here we need the full action and its
-- jets for the old associator even in the absence of a comparison arrow.
private lemma tw912_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩


private theorem tw912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

private lemma tw912_f4_at_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma tw912_family_piece_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma tw912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (tw912_family_piece_analyticOnNhd hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

-- On a nested source the inverse-coordinate test is available for the
-- prescribed unit.  It therefore equals the F.8 unit on the inner target.
private lemma tw912_identify (sq : T_9_12_joint_operator_square_v1)
    (alg : T_f_1_local_model_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {S U : Set F1PhasePt} {Φ : E → F1PhasePt → F1PhasePt}
    {φs φt ki kj : E → F1ZSym → F1ZSym}
    (D : E → Set F1PhasePt) (J : E → F1ZSym)
    (windows : h912ReturnWindowsV1 Ω S U Φ φs φt ki kj)
    (norm : ∀ p ∈ Ω, U ⊆ D p ∧ f1ZIsAnalytic 0 (D p) (J p) ∧ f1FirstUnitClass (D p) (J p) ∧
      f1ZEqOn (D p) (f1ZProd 0 0 (f1ZAdjoint 0 (J p)) (J p)) f1ZOne)
    (act : ∀ p ∈ Ω, ∀ W, IsOpen W → f1IsConic W → W ⊆ S → MapsTo (Φ p) U W →
      ∀ m X, f1ZIsAnalytic m W X →
        f1ZEqOn U (ki p (φs p X)) (f1ZProd m 0 (f1ZProd 0 m (J p) (φt p (kj p X)))
          (f1ZAdjoint 0 (J p)))) :
    f4FamilyIsAnalytic 0 Ω U J ∧ f4FamilyIsAnalytic 0 Ω U (fun p => f1ZAdjoint 0 (J p)) ∧
    ∀ m X, f4FamilyIsAnalytic m Ω S X →
      h912SymbolEquationV1 m Ω U (fun p => ki p (φs p (X p)))
        (fun p => f1ZProd m 0 (f1ZProd 0 m (J p) (φt p (kj p (X p)))) (f1ZAdjoint 0 (J p))) := by
  obtain ⟨hΩ,hS,hSc,hU,hUc,hUs,T,V,M,N,kji,φti,Ψ,hV,hVc,hVS,hUT,
    geom,back,ret,y,inv,src,front⟩ := windows
  obtain ⟨P,hP,hPa,hUnique,hJet⟩ :=
    sq Ω S T V U M N φs φt ki kj kji φti Φ Ψ hΩ hV hVc hVS hU hUc hUT hUs
      (fun p hp => ⟨(geom p hp).1,(geom p hp).2.2⟩)
      (fun p hp m X hX =>
        ⟨(((geom p hp).2.1 V U hV hVc Subset.rfl hU hUc Subset.rfl (geom p hp).2.2.2.1).2.2.2.2.1
          m X (tw912_analytic_mono hV hVc hVS hX)).1,back p hp m X hX⟩)
      ret y inv src front
  have hPJ : ∀ p ∈ Ω, f1ZEqOn U (P p) (J p) := by
    intro p hp
    obtain ⟨hD,hJ,h1,h2⟩ := norm p hp
    have hFirst : f1FirstUnitClass U (J p) :=
      ⟨fun d hd q hq => h1.1 d hd q (hD hq), fun q hq => h1.2 q (hD hq)⟩
    have hJP := (hUnique p hp).2.2.2.2 (J p)
      (tw912_analytic_mono hU hUc hD hJ) hFirst (fun d q hq => h2 d q (hD hq))
      (act p hp V hV hVc hVS (geom p hp).2.2.2.1 0)
    exact fun d q hq => (hJP d q hq).symm
  have hPaJ : ∀ p ∈ Ω, f1ZEqOn U (f1ZAdjoint 0 (P p)) (f1ZAdjoint 0 (J p)) :=
    fun p hp => alg.2.2.2.2.2.2.2.2.2.2.2.2.1 U hU hUc 0 (P p) (J p) (hPJ p hp)
  refine ⟨tw912_family_congr hP hPJ,tw912_family_congr hPa hPaJ,?_⟩
  intro m X hX
  have hL := (hJet m X hX).1
  have hA := fun p hp => act p hp S hS hSc Subset.rfl
    (fun _ hq => hVS ((geom p hp).2.2.2.1 hq)) m (X p) (tw912_f4_at_param hX hp)
  exact tw912_eq jets hL (tw912_family_congr hL hA) hA

private theorem tw912_edge
    (old : T_h_4c2d_original_double_parent_joint_inverse_v1_projective_v1)
    (phase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1) :
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let Φ (i j : ι) (p : H1PassiveParameterV1 k) :=
      f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    let tag (i j : ι) (p : H1PassiveParameterV1 k) (q : F1PhasePt) :=
      ∃ b : β, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        p ∈ (F.base.opParent b).param ∧ q ∈ (F.base.opParent b).U_i
    ∀ i j p₀ q₀, p₀ ∈ F.param → tag i j p₀ q₀ →
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (S T V W : Set F1PhasePt)
        (r : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ F.param ∧ q₀ ∈ W ∧
        (∀ p ∈ Ω, S ⊆ (Q p).UOp j ∧ T ⊆ (Q p).OOp i j ∧ V ⊆ (Q p).OOp j i) ∧
        ∀ Δ, IsOpen Δ → Δ ⊆ Ω →
          h912InverseEdgeV1 Δ S T V W (Φ i j) (Φ j i) (fun p => (Q p).phiOp i j) r := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F Q Φ tag
  let P := H1PassiveParameterV1 k
  have fib (p : P) (hp : p ∈ F.param) :
      IsIndependentOperatorObjectV2 (L p.1 p.2) (Q p) :=
    F.base.fibre p (F.param_subset hp)
  rintro i j p₀ q₀ hp ⟨b,rfl,rfl,hpb,hqb⟩
  let H := F.base.opParent b
  let u := H.i
  let v := H.j
  obtain ⟨Ω,S,T,Vr,W,r,hΩ,hpΩ,hB,hF,hS,hSc,_,hT,hTc,_,hTH,hV,hVc,hVS,hW,hWc,hWT,
    hqW,e,forward,reverse⟩ :=
    old F u v H.param H.U_i H.param_open H.U_i_open H.U_i_conic
      (fun p hp' => (H.actual p hp').1) H.forward_phase_an H.forward_coordinates.1
      p₀ q₀ hpb hp hqb
  have hT' (p : P) (hz : p ∈ Ω) : T ⊆ (Q p).OOp u v :=
    hTH.trans (H.actual p (hB hz)).1
  have hV' (p : P) (hz : p ∈ Ω) : Vr ⊆ (Q p).OOp v u := by
    intro z hx
    have hmaps := ((fib p (hF hz)).2.2.2.2.2.1 u v).2
    have hzs := hmaps (hT' p hz ((e p hz).2.2.1 hx))
    exact ((e p hz).2.2.2.2.2.1 z hx) ▸ hzs
  refine ⟨Ω,S,T,Vr,W,r,hΩ,hpΩ,hF,hqW,
    fun p hz => ⟨(e p hz).1,hT' p hz,hV' p hz⟩,?_⟩
  intro Δ hΔo hΔ
  refine ⟨⟨hΔo,hS,hSc,hT,hTc,?_,?_,fun p hz => (e p (hΔ hz)).2.1,?_,?_⟩,
    ⟨hΔo,hT,hTc,hV,hVc,?_,?_,fun p hz => (e p (hΔ hz)).2.2.1,
      fun p hz => (e p (hΔ hz)).2.2.2.2.2.2.1,?_⟩,
    hVS,hW,hWc,hWT,fun p hz => (e p (hΔ hz)).2.2.2.1,
    fun p hz => (e p (hΔ hz)).2.2.2.2.1,
    fun p hz => (e p (hΔ hz)).2.2.2.2.2.2.2.1,
    fun p hz => (e p (hΔ hz)).2.2.2.2.2.2.2.2⟩
  · exact H.forward_phase_an.continuousOn.mono (prod_mono (hΔ.trans hB) hTH)
  · exact fun _ _ q _ => tw912_scale _ _ q
  · intro p hz X Y hX hXc hXS hY hYc hYT
    exact (fib p (hF (hΔ hz))).2.1 u v X Y hX hXc (hXS.trans (e p (hΔ hz)).1)
      hY hYc (hYT.trans (hT' p (hΔ hz)))
  · intro B X Y hBo hBΔ hX hXc hXS hY hYc hYT hmap m A hA
    exact forward B X Y m A hBo (hBΔ.trans hΔ) hX hXc hXS hY hYc hYT hmap hA
  · have hSub : Δ ×ˢ Vr ⊆ h4RelOldDoublePhaseV1 O F.param v u :=
      fun x hx => ⟨hF (hΔ hx.1), hV' x.1 (hΔ hx.1) hx.2⟩
    exact (((phase F).2.2 v u).continuousOn.mono hSub).snd
  · exact fun _ _ q _ => tw912_scale _ _ q
  · intro B X Y hBo hBΔ hX hXc hXT hY hYc hYV hmap m A hA
    exact reverse B X Y m A hBo (hBΔ.trans hΔ) hX hXc hXT hY hYc hYV hmap hA

private lemma tw912_associator (sq : T_9_12_joint_operator_square_v1)
    (alg : T_f_1_local_model_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Δ : Set E} {St Z : Set F1PhasePt} {Λ : E → ℂ}
    {Q : E → IndependentOperatorTuple ι} {i j l : ι}
    (hO : ∀ p ∈ Δ, IsIndependentOperatorObjectV2 (Λ p) (Q p))
    (htri : h912TriangleWindowsV1 Δ St Z Q i j l) :
    f4FamilyIsAnalytic 0 Δ Z (fun p => (Q p).COp i j l) ∧
    f4FamilyIsAnalytic 0 Δ Z (fun p => f1ZAdjoint 0 ((Q p).COp i j l)) ∧
    ∀ m X, f4FamilyIsAnalytic m Δ St X →
      h912SymbolEquationV1 m Δ Z
        (fun p => (Q p).phiOp i j ((Q p).phiOp j l (X p)))
        (fun p => f1ZProd m 0 (f1ZProd 0 m ((Q p).COp i j l) ((Q p).phiOp i l (X p)))
          (f1ZAdjoint 0 ((Q p).COp i j l))) := by
  have hJ := tw912_identify sq alg jets (fun p => (Q p).O3Op i j l)
    (fun p => (Q p).COp i j l) htri.2
    (fun p hz => by
      have hK := (hO p hz).1.2.2.2.2.2.2.2.1 i j l
      exact ⟨(htri.1 p hz).2,hK.1,hK.2.1,hK.2.2.1⟩)
    (fun p hz X ho hc hX hm => (hO p hz).2.2.1 i j l X Z ho hc
      (hX.trans (htri.1 p hz).1) htri.2.2.2.2.1 htri.2.2.2.2.2.1 (htri.1 p hz).2 hm)
  exact hJ

/-- Read the exact H.1 parents. The actual inverse phase is continuous
on the reverse tube because the inverse identities place it on the
relative opposite overlap. Use the direct transition as the reference
path on the old triple and identify the normalized unit there. -/
private theorem S_9_12_original_triangle_windows_v1_projective_v1_v1
    (win : T_9_12_pointed_return_windows_v1)
    (old : T_h_4c2d_original_double_parent_joint_inverse_v1_projective_v1)
    (phase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (inter : T_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_projective_v1)
    (sq : T_9_12_joint_operator_square_v1)
    (alg : T_f_1_local_model_v1) (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_original_triangle_windows_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F Q Φ tag result
  let P := H1PassiveParameterV1 k
  have fib (p : P) (hp : p ∈ F.param) :
      IsIndependentOperatorObjectV2 (L p.1 p.2) (Q p) :=
    F.base.fibre p (F.param_subset hp)
  have edge := tw912_edge old phase F
  have triangle : ∀ i j l p₀ q₀, q₀ ∈ f1ConicSector →
      (p₀,f1PhaseToContact q₀) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
        u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op i j l} →
      tag i j p₀ q₀ → tag j l p₀ (Φ i j p₀ q₀) → tag i l p₀ q₀ →
      result i j l p₀ q₀ := by
    intro i j l p₀ q₀ hsec hint aij ajl ail
    obtain ⟨A,Y,hA,hY,hp,hy,hsub⟩ :=
      isOpen_prod_iff.mp isOpen_interior p₀ (f1PhaseToContact q₀) hint
    have hAF : A ⊆ F.param := by
      intro p h
      have hx : (p,f1PhaseToContact q₀) ∈ A ×ˢ Y := ⟨h,hy⟩
      exact (interior_subset (hsub hx)).1
    let G := h4RelDoubleConeV1 Y
    have hG (p : P) (hz : p ∈ A) : G ⊆ (Q p).O3Op i j l := by
      intro z hx
      have hzy : (p,f1PhaseToContact z) ∈ A ×ˢ Y := ⟨hz,hx.2⟩
      have hOne : f1ContactToPhase (f1PhaseToContact z) 1 ∈ (Q p).O3Op i j l :=
        (interior_subset (hsub hzy)).2
      have hScaled := ((fib p (hAF hz)).1.2.2.1 i j l).2.1 _ hOne (z.2 0) hx.1
      rwa [tw912_lift_scale,mul_one,tw912_reconstruct hx.1] at hScaled
    obtain ⟨Bi,Si,Ti,Vi,Wi,ri,oi,pi,_,qi,_,ei⟩ := edge i j p₀ q₀ (hAF hp) aij
    obtain ⟨Bs,Ss,Ts,Vs,Ws,rs,os,ps,_,qs,_,es⟩ := edge j l p₀ (Φ i j p₀ q₀) (hAF hp) ajl
    obtain ⟨Bt,St,Tt,Vt,Wt,rt,ot,pt,_,qt,ht,et⟩ := edge i l p₀ q₀ (hAF hp) ail
    let B := A ∩ (Bi ∩ (Bs ∩ Bt))
    have hB : IsOpen B := hA.inter (oi.inter (os.inter ot))
    have hpB : p₀ ∈ B := ⟨hp,pi,ps,pt⟩
    have hBA : B ⊆ A := inter_subset_left
    have hi := ei B hB (fun _ h => h.2.1)
    have hs := es B hB (fun _ h => h.2.2.1)
    have he := et B hB (fun _ h => h.2.2.2)
    have hid := (win (E := P)).1 B St hB he.fwd.srcOpen he.fwd.srcConic
    obtain ⟨Ω,W,hΩ,hpΩ,hΩB,hW,hWc,hqW,hWcSub,maps,windows⟩ :=
      (win (E := P)).2 hs.fwd hi.fwd hid he G (tw912_cone_open hY) (tw912_cone_conic Y)
        (fun _ h => h.1)
        (fun p hz z hx => tw912_classical (fib p (hAF (hBA hz))) i j l z (hG p (hBA hz) hx))
        p₀ hpB q₀ ⟨hsec,hy⟩ (hi.innerSub qi) (hs.innerSub qs) qt
        (he.fwd.maps p₀ hpB (he.innerSub qt))
    have hΩA := hΩB.trans hBA
    refine ⟨Ω,St,W,hΩ,hpΩ,hΩA.trans hAF,hW,hWc,hqW,?_,?_⟩
    · intro p hz
      exact ⟨fun _ hx => (fib p (hAF (hΩA hz))).2.2.2.2.2.2.1 i j l
        (hG p (hΩA hz) (hWcSub hx)),(maps p hz).2.2⟩
    intro Δ Z hΔo hΔ hZ hZc hZW
    have htri : h912TriangleWindowsV1 Δ St Z Q i j l := by
      refine ⟨?_,windows Δ Z hΔo hΔ hZ hZc hZW⟩
      intro p hz
      exact ⟨(ht p (hΩB (hΔ hz)).2.2.2).1,(hZW.trans hWcSub).trans (hG p (hΩA (hΔ hz)))⟩
    refine ⟨htri,?_⟩
    exact tw912_associator sq alg jets (Λ := fun p => L p.1 p.2)
      (fun p hz => fib p (hAF (hΩA (hΔ hz)))) htri
  refine ⟨edge,triangle,?_⟩
  intro i j l b c u₀ sky lift W h3 h4 hnear han hsub t ht p₀ q₀
  have hnear' : ∀ᶠ u in 𝓝 u₀, u.1.1 ∈ F.param ∧ u.1.2 ∈ W u.1.1 ∧
      AtlasInChart (Q u.1.1).OY (sky u) i ∧
      ∀ r : Fin 2, AtlasInChart (Q u.1.1).OY (sky u) (![j,l] r) := by
    refine hnear.mono ?_
    rintro u ⟨hp,hw,hi,hj,hl⟩
    refine ⟨hp,hw,hi,?_⟩
    intro r
    fin_cases r
    · exact hj
    · exact hl
  have hh := inter F i ![j,l] b c u₀ W h3 h4 hnear' han hsub
  refine triangle i j l p₀ q₀ (show t ≠ 0 from ht) ?_
  have hq : f1PhaseToContact q₀ = (lift u₀).2 := tw912_project _ ht
  rw [hq]
  refine interior_mono ?_ hh
  intro u hx
  exact ⟨hx.1,hx.2.1 0 1⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_original_triangle_windows_v1_projective_v1_v1
    (arg0 : T_9_12_pointed_return_windows_v1)
    (arg1 : T_h_4c2d_original_double_parent_joint_inverse_v1_projective_v1)
    (arg2 : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (arg3 : T_9_12_joint_operator_square_v1)
    (arg4 : T_f_1_local_model_v1)
    (arg5 : T_h_5_finite_analytic_jets_v1) :
    T_9_12_original_triangle_windows_v1_projective_v1 := by
  have aux0 : T_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_literal_finite_triples_quads_interior_from_incidence_v1_projective_v1_v1
  exact @ProjectiveStep1.S_9_12_original_triangle_windows_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@aux0) (@arg3) (@arg4) (@arg5)

end ProjectiveTwistorEinsteinGerms.Cards
end
