module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_generated_central_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Amplitude Filter
open scoped Topology

private theorem mgcs_cubicSkyFieldZero (ideals : T_5_ideal_calculus) (U : Set P9Pt) (op : IsOpen U)
    (h f : P9Pt → ℂ) (cubic : h ∈ k5CubicGauge U) (z : P9Pt) (mem : z ∈ U) (sky : z ∈ k5Sky) :
    p9ContactField h f z = 0 := by
  have calcI := ideals 5 k5NormalIdx U op
  have zero (b : Fin 5) (hb : b ∈ k5NormalIdx) : z b = 0 := by
    simp only [k5NormalIdx, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact sky.1
    · exact sky.2.1
    · exact sky.2.2
  have hz := calcI.2.2.2.2.2.1 2 h cubic z mem zero
  have dh (b : Fin 5) : p9D b h z = 0 :=
    calcI.2.2.2.2.2.1 1 _ (calcI.2.2.2.2.2.2.2.1 2 h b cubic) z mem zero
  simp [p9ContactField, hz, dh]

private theorem mgcs_cubicGeneratedCenter (ideals : T_5_ideal_calculus) (N : ℕ)
    (U : Set P9Pt) (op : IsOpen U) (h : ℕ → P9Pt → ℂ) (cubic : ∀ d, h d ∈ k5CubicGauge U)
    (i j : K5Chart) (z : P9Pt) (mem : k5Transition i j z ∈ U)
    (sky : k5Transition i j z ∈ k5Sky) (q : Fin 5) :
    generationPointFromLog N h i j z q = algebraMap ℂ _ (k5Transition i j z q) := by
  let y := k5Transition i j z
  have vanish (f : P9Pt → JetAlgebra N) : generationLogAction N h f y = 0 := by
    unfold generationLogAction
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    rw [mgcs_cubicSkyFieldZero ideals U op _ _ (cubic _) y mem sky, map_zero, zero_mul]
  unfold generationPointFromLog
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Function.iterate_succ_apply', vanish, mul_zero]
  · simp

private theorem mgcs_generatedCentralSky (ideals : T_5_ideal_calculus) (flat : T_5_flat_charts_cocycle)
    (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    {k : ℕ} {a : GenerationInput k} {P : GenerationPresentation} {C : GenerationStages k}
    (run : IsSec5SourceExecution P a C) (N : ℕ) (p : GenerationParam k) (hp : p ∈ a.base)
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z) (q : Fin 5) :
    (C N p).point i j z q = algebraMap ℂ _ (k5Transition i j z q) := by
  obtain ⟨_, _, orientation, all⟩ := run
  obtain ⟨stages, _, _, _, _, generated, cubic, _⟩ := all p hp
  obtain ⟨⟨δ, R, hδ, hR, tubes⟩, openOv, diag, skyOv, _, inverse, _⟩ := stages N
  have chart (s : K5Chart) (y : P9Pt) (hy : CompactModelSky y) : y ∈ (C N p).chart s := by
    apply tubes s
    exact ⟨by simpa [hy.1.1] using hδ, by simpa [hy.1.2.1] using hδ,
      by simpa [hy.1.2.2] using hδ, hy.2.1.trans_lt hR, hy.2.2.trans_lt hR⟩
  let y := k5Transition i j z
  have zy := flat.2.1 i j z hz.2.1
  have zIn := chart i z hz.1
  have yIn := chart j y hz.2.2
  have hxy := skyOv i j z zIn hz.1.1 hz.2.1 yIn
  have hyx := skyOv j i y yIn hz.2.2.1 zy.1 (zy.2.symm ▸ zIn)
  by_cases eq : i = j
  · subst j
    rw [(flat.1 i z).2.1]
    exact (diag i).2 z zIn q
  by_cases ind : P.independent i j
  · rw [generated N i j ind z hxy q]
    exact mgcs_cubicGeneratedCenter ideals N _ (openOv j i).1 _ (cubic N i j) i j z hyx hz.2.2.1 q
  · have rev : P.independent j i := by
      by_contra bad
      exact ind ((orientation i j eq).mpr bad)
    have yx (b : Fin 5) : (C N p).point j i y b = algebraMap ℂ _ (z b) := by
      rw [generated N j i rev y hyx b]
      have o := mgcs_cubicGeneratedCenter ideals N _ (openOv i j).1 _ (cubic N j i) j i y
        (zy.2.symm ▸ hxy) (zy.2.symm ▸ hz.1.1) b
      exact o.trans (congrArg (fun w : P9Pt => algebraMap ℂ (JetAlgebra N) (w b)) zy.2)
    have constLift (c : ℂ) (ε : ℂ) : jetLift N (algebraMap ℂ _ c) ε = c := by
      have polynomial : coefficientPolynomial N (algebraMap ℂ _ c) = Polynomial.C c := by
        ext b
        change jetCoeff N (algebraMap ℂ _ c) b = _
        rw [(basic N).2.2.2.1]
        simp [Polynomial.coeff_C]
      change (coefficientPolynomial N (algebraMap ℂ _ c)).eval ε = c
      rw [polynomial, Polynomial.eval_C]
    have composite := (inverse j i y hyx).2 q
    unfold generationPointComp at composite
    simp only [yx, constLift] at composite
    exact (liftJet N _).symm.trans composite

private theorem mgcs_generatedCentralPhysicalReadback
    (ideals : T_5_ideal_calculus) (flat : T_5_flat_charts_cocycle) (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) {N : ℕ} {p : GenerationParam k} (hp : p ∈ a.base)
    {D : GenerationDomains} {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (raw : L.toRawSourceOpticalLift = (E.readout N p).lift)
    (transport : IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) D L A (E.readout N p))
    (i j : K5Chart) (z : P9Pt) (retained : CompactModelSkyOverlap i j z) :
    let z' := k5Transition i j z
    let w := L.chartToPhysical 0 i z
    let w' := L.chartToPhysical 0 j z'
    let τ := hitTransition (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius P.physicalChart
    let O := fun c d : K5Chart => hitOverlap (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius
      (P.physicalChart c) (P.physicalChart d)
    w ∈ canonChart A.chartRadius (P.physicalChart i) ∧ w' ∈ canonChart A.chartRadius (P.physicalChart j) ∧
    τ i j w = w' ∧ (AtlasSame O τ (i, w) (j, w') ↔ w ∈ O i j) := by
  intro z' w w' τ O
  have stage := (run.1.2.2.2 p hp).1 N
  obtain ⟨⟨δ, R, hδ, hR, tubes⟩, _, _, skyOverlap, _⟩ := stage
  have chart (c : K5Chart) (y : P9Pt) (hy : CompactModelSky y) : y ∈ (E.stage N p).chart c :=
    tubes c ⟨by simpa [hy.1.1] using hδ, by simpa [hy.1.2.1] using hδ,
      by simpa [hy.1.2.2] using hδ, hy.2.1.trans_lt hR, hy.2.2.trans_lt hR⟩
  have zi := chart i z retained.1
  have zj := chart j z' retained.2.2
  have ov := skyOverlap i j z zi retained.1.1 retained.2.1 zj
  let ψ := fun ε => match L.raw ε with
    | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
  have good := (run.2 p hp N).1.1
  have constPoint : ψ 0 = z' := by
    funext l
    have reads := (good.2.2.2.2 i j z ov l).2
    have flatPoint := mgcs_generatedCentralSky ideals flat basic liftJet run.1 N p hp i j z retained l
    have same := congrArg (residue N) (reads.symm.trans flatPoint)
    rw [res] at same
    change (match L.toRawSourceOpticalLift.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z l) = z' l
    rw [raw]
    exact same.trans ((residue N).commutes (z' l))
  have eq : τ i j w = w' := by
    funext l
    have h := congrArg (residue N) (transport.2.2.2.1 i j z ov l)
    rw [res, res] at h
    change L.chartToPhysical 0 j (ψ 0) l = τ i j w l at h
    rw [constPoint] at h
    exact h.symm
  have canon (c : K5Chart) (y : P9Pt) (inside : y ∈ (E.stage N p).chart c) :
      L.chartToPhysical 0 c y ∈ canonChart A.chartRadius (P.physicalChart c) :=
    (transport.2.2.2.2.2 c y inside).2.2.2.2.2.2.1.self_of_nhds
  exact ⟨canon i z zi, canon j z' zj, eq, fun h => h.1, fun h => ⟨h, eq⟩⟩

private theorem mgcs_residueGeneratedPoint (N : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart)
    (x : P9Pt) (q : Fin 5) :
    residue N (generationPointFromLog N h i j x q) = k5Transition i j x q := by
  have zero (f : P9Pt → JetAlgebra N) (y : P9Pt) : residue N (generationLogAction N h f y) = 0 := by
    unfold generationLogAction
    simp [map_sum, map_mul, map_pow, residue_parameter, pow_add, pow_succ]
  unfold generationPointFromLog
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
    exact (residue N).commutes _
  · intro m _ hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Function.iterate_succ_apply', map_mul, zero, mul_zero]
  · simp

private theorem mgcs_generatedRawFlatOverlapGerm
    (ideals : T_5_ideal_calculus) (flat : T_5_flat_charts_cocycle) (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (N : ℕ) (p : GenerationParam k) (hp : p ∈ a.base)
    (i j : K5Chart) (z : P9Pt) (kept : CompactModelSkyOverlap i j z) :
    let ψ := fun x : P9Pt => match (E.readout N p).lift.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j x
    ψ =ᶠ[𝓝 z] k5Transition i j := by
  intro ψ
  let C := E.stage N p
  let y := fun x : P9Pt => fun b => residue N (C.point i j x b)
  obtain ⟨stages, _, _, _, _, generated, _, _⟩ := run.1.2.2.2 p hp
  obtain ⟨⟨δ, R, hδ, hR, tubes⟩, opens, diag, skyOv, _, inverse, _⟩ := stages N
  have chart (c : K5Chart) (u : P9Pt) (hu : CompactModelSky u) : u ∈ C.chart c :=
    tubes c ⟨by simpa [hu.1.1] using hδ, by simpa [hu.1.2.1] using hδ,
      by simpa [hu.1.2.2] using hδ, hu.2.1.trans_lt hR, hu.2.2.trans_lt hR⟩
  have ov := skyOv i j z (chart i z kept.1) kept.1.1 kept.2.1 (chart j _ kept.2.2)
  have read := (run.2 p hp N).1.1.2.2.2.2
  have readAt (x : P9Pt) (hx : x ∈ C.overlap i j) : y x = ψ x := by
    funext b
    exact (congrArg (residue N) (read i j x hx b).2).trans (res N _)
  have marked : ψ z = k5Transition i j z := by
    rw [← readAt z ov]
    funext b
    exact (congrArg (residue N) (mgcs_generatedCentralSky ideals flat basic liftJet run.1 N p hp i j z kept b)).trans
      ((residue N).commutes _)
  have continuous : ContinuousAt ψ z := by
    apply continuousAt_pi.mpr
    intro b
    exact (((read i j z ov b).1).comp (f := fun x : P9Pt => ((0 : ℂ), x))
      (analyticAt_const.prod analyticAt_id)).continuousAt
  have fOv : ∀ᶠ x in 𝓝 z, x ∈ C.overlap i j := (opens i j).1.mem_nhds ov
  have rOv : ∀ᶠ x in 𝓝 z, ψ x ∈ k5Overlap j i := by
    have atMark : ψ z ∈ k5Overlap j i := marked.symm ▸ (flat.2.1 i j z kept.2.1).1
    have stay (d : Fin 5) (h : ψ z d ≠ 0) : ∀ᶠ x in 𝓝 z, ψ x d ≠ 0 :=
      ((continuous_apply d).continuousAt.comp continuous).eventually_ne h
    by_cases h₁ : j.1 = i.1 <;> by_cases h₂ : j.2 = i.2
    · exact Filter.Eventually.of_forall fun x => ⟨fun h => (h h₁).elim, fun h => (h h₂).elim⟩
    · filter_upwards [stay 2 (atMark.2 h₂)] with x hx
      exact ⟨fun h => (h h₁).elim, fun _ => hx⟩
    · filter_upwards [stay 4 (atMark.1 h₁)] with x hx
      exact ⟨fun _ => hx, fun h => (h h₂).elim⟩
    · filter_upwards [stay 4 (atMark.1 h₁), stay 2 (atMark.2 h₂)] with x hx hx'
      exact ⟨fun _ => hx, fun _ => hx'⟩
  have val (v : JetAlgebra N) : jetLift N v 0 = residue N v :=
    (res N (jetLift N v)).symm.trans (congrArg (residue N) (liftJet N v))
  filter_upwards [fOv, rOv] with x hx hy
  rw [← readAt x hx] at hy ⊢
  by_cases eq : i = j
  · subst j
    rw [(flat.1 i x).2.1]
    funext b
    exact (congrArg (residue N) ((diag i).2 x ((opens i i).2 hx) b)).trans ((residue N).commutes _)
  by_cases ind : P.independent i j
  · funext b
    exact (congrArg (residue N) (generated N i j ind x hx b)).trans (mgcs_residueGeneratedPoint N _ i j x b)
  have rev : P.independent j i := by
    by_contra bad
    exact ind ((run.1.2.2.1 i j eq).mpr bad)
  have inv := inverse i j x hx
  have back : k5Transition j i (y x) = x := by
    funext b
    have comp := congrArg (residue N) (inv.2 b)
    unfold generationPointComp at comp
    rw [res] at comp
    simp only [val] at comp
    change residue N (C.point j i (y x) b) = _ at comp
    rw [generated N j i rev (y x) inv.1 b, mgcs_residueGeneratedPoint] at comp
    exact comp.trans ((residue N).commutes _)
  exact ((flat.2.1 j i (y x) hy).2).symm.trans (congrArg (k5Transition i j) back)

private theorem mgcs_sourceFlatScalarJet (i : K5Chart) (x : MPt) (q : K5Dir) :
    let a := x (p1Hat i.2, p1Hat i.1)
    let b := x (p1Other i.2, p1Hat i.1)
    let c := x (p1Hat i.2, p1Other i.1)
    let d := x (p1Other i.2, p1Other i.1)
    k5Jet1 (sourceFlatScalar i x) q = ![a + q 1 * c, b + q 1 * d, q 0, -(c + q 0 * d), q 1] := by
  intro a b c d
  let π₀ := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ)
  have h := (((hasFDerivAt_const (𝕜 := ℂ) a q).add (π₀.hasFDerivAt.mul_const b)).add
    (π₁.hasFDerivAt.mul_const c)).add ((π₀.hasFDerivAt.mul π₁.hasFDerivAt).mul_const d)
  unfold k5Jet1
  change _ = _
  have eqd : fderiv ℂ (sourceFlatScalar i x) q = _ := h.fderiv
  rw [eqd]
  funext l
  fin_cases l <;> simp [sourceFlatScalar, π₀, π₁, a, b, c, d] <;> ring

private theorem mgcs_flatGraphTransition (i j : K5Chart) (x : MPt) (q : K5Dir)
    (hq : k5Jet1 (sourceFlatScalar i x) q ∈ k5Overlap i j) :
    let z := k5Transition i j (k5Jet1 (sourceFlatScalar i x) q)
    z = k5Jet1 (sourceFlatScalar j x) (k5GraphQ z) := by
  intro z
  rw [mgcs_sourceFlatScalarJet] at hq
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  dsimp only [z]
  rw [mgcs_sourceFlatScalarJet, mgcs_sourceFlatScalarJet]
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    simp_all [k5Overlap, k5Transition, k5FlipPi, k5FlipKappa, k5GraphQ, p1Hat, p1Other]
  all_goals try obtain ⟨h₀, h₁⟩ := hq
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring

private theorem mgcs_generatedFlatScalarFamily
    (ideals : T_5_ideal_calculus) (flat : T_5_flat_charts_cocycle) (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (N : ℕ) (p : GenerationParam k) (hp : p ∈ a.base)
    (i j : K5Chart) (q : K5Dir) (kept : CompactModelSkyOverlap i j ![0, 0, q 0, 0, q 1]) :
    let ψ := fun x : P9Pt => match (E.readout N p).lift.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j x
    (∀ x, generationEvaluation (sourceFlatScalar (false, false) x) = x) ∧
    ∀ᶠ u : MPt × K5Dir in 𝓝 (0, q),
      let z := ψ (k5Jet1 (sourceFlatScalar i u.1) u.2)
      z = k5Jet1 (sourceFlatScalar j u.1) (k5GraphQ z) := by
  intro ψ
  constructor
  · intro x
    funext l
    obtain ⟨b, c⟩ := l
    fin_cases b <;> fin_cases c <;> simp [generationEvaluation, sourceFlatScalar, p1Hat, p1Other]
    all_goals ring
  let g := fun u : MPt × K5Dir => k5Jet1 (sourceFlatScalar i u.1) u.2
  let z₀ : P9Pt := ![0, 0, q 0, 0, q 1]
  have g0 : g (0, q) = z₀ := by simp [g, mgcs_sourceFlatScalarJet, z₀]
  have cont : Continuous g := by
    simp only [g, mgcs_sourceFlatScalarJet]
    apply continuous_pi
    intro l
    fin_cases l <;> dsimp <;> fun_prop
  have germ := mgcs_generatedRawFlatOverlapGerm ideals flat basic liftJet res run N p hp i j z₀ kept
  have localRaw : ∀ᶠ u : MPt × K5Dir in 𝓝 (0, q), ψ (g u) = k5Transition i j (g u) :=
    (g0 ▸ cont.continuousAt : Tendsto g (𝓝 (0, q)) (𝓝 z₀)).eventually germ
  have openFlat : IsOpen (k5Overlap i j) := by
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2
    · simp [k5Overlap, h₁, h₂]
    · simpa [k5Overlap, h₁, h₂] using (isOpen_ne_fun (continuous_apply (2 : Fin 5) : Continuous fun x : P9Pt => x 2) continuous_const)
    · simpa [k5Overlap, h₁, h₂] using (isOpen_ne_fun (continuous_apply (4 : Fin 5) : Continuous fun x : P9Pt => x 4) continuous_const)
    · simpa [k5Overlap, h₁, h₂, Set.ofPred_and] using
        ((isOpen_ne_fun (continuous_apply (4 : Fin 5) : Continuous fun x : P9Pt => x 4) continuous_const).inter
          (isOpen_ne_fun (continuous_apply (2 : Fin 5) : Continuous fun x : P9Pt => x 2) continuous_const))
  filter_upwards [localRaw,
    (cont.isOpen_preimage _ openFlat).mem_nhds (show g (0, q) ∈ k5Overlap i j by rw [g0]; exact kept.2.1)] with u h hu
  dsimp only
  change ψ (g u) = k5Jet1 _ (k5GraphQ (ψ (g u)))
  rw [h]
  exact mgcs_flatGraphTransition i j u.1 u.2 hu

theorem S_5_moser_generated_central_sky_v1_v1
    (ideals : T_5_ideal_calculus)
    (flat : T_5_flat_charts_cocycle)
    (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue) :
    T_5_moser_generated_central_sky_v1 :=
  ⟨mgcs_generatedCentralSky ideals flat basic liftJet,
    mgcs_generatedCentralPhysicalReadback ideals flat basic liftJet res,
    mgcs_generatedRawFlatOverlapGerm ideals flat basic liftJet res,
    mgcs_sourceFlatScalarJet,
    mgcs_generatedFlatScalarFamily ideals flat basic liftJet res⟩

end ProjectiveTwistorEinsteinGerms.Cards
