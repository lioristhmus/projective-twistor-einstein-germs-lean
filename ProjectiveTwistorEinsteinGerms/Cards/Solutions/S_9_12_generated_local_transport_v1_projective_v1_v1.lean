module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_local_transport_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

-- Elementary symbol facts from the incidence and operator square proofs.
private theorem gen912_f4_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hEq : ∀ p ∈ Ω, f1ZEqOn U (A p) (B p)) :
    f4FamilyIsAnalytic m Ω U B := by
  rcases hA with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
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

private theorem gen912_f4_at_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private theorem sq912_family_piece_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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


private theorem pull912_f4_coordY {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {U : Set F1PhasePt}
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY l) := by
  refine ⟨⟨hΩ, hUo, hUc, fun _ _ d hd _ _ => by simp [f1ZCoordY, f1OfDrop, hd], fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · cases r with
    | zero =>
      intro x _
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt))).analyticAt x
    | succ r => intro _ _; exact analyticAt_const
  · intro _ _ q _ c _
    cases r with
    | zero => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ r => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
  · intro S K _ _ hKc _
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun _ _ => ⟨le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      have hqM : ‖q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      have h1 : ‖q.1 l‖ ≤ ‖q‖ := (norm_le_pi_norm q.1 l).trans (le_max_left ‖q.1‖ ‖q.2‖)
      have hle : ‖q.1 l‖ ≤ max M 0 := h1.trans (hqM.trans (le_max_left M 0))
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero, le_refl, ↓reduceIte,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact hle
    | succ r => simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]; positivity

private theorem pull912_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem pull912_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem pull912_f1ContactToPhase_cont :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) :=
  Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem pull912_f1PhaseToContact_contOn : ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
  continuousWithinAt_pi.mpr fun i => by
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private theorem pull912_f1ContactSymplect_homog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

-- In finite dimension the joint left inverse forces the full derivative
-- to be onto. This supplies the right inverse on a joint neighborhood,
-- even though the reverse ray overlap was only given fibre by fibre.
private theorem genLocal_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {f g : E → E} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x))
    (h : ∀ᶠ z in 𝓝 x, g (f z) = z) : ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  have hd := (hg.differentiableAt.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (show g ∘ f =ᶠ[𝓝 x] id from h))
  have hleft (v : E) : fderiv ℂ g (f x) (fderiv ℂ f x v) = v :=
    congrArg (fun L : E →L[ℂ] E => L v) hd
  have hi : Function.Injective (fderiv ℂ f x).toLinearMap :=
    (show Function.LeftInverse (fderiv ℂ g (f x)) (fderiv ℂ f x) from hleft).injective
  have hs : (fderiv ℂ f x).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)
  rw [← hf.hasStrictFDerivAt.map_nhds_eq_of_surj hs, eventually_map]
  exact h.mono fun _ he => congrArg f he

-- Read the actual coordinate and the actual multiplier on the ray
-- overlap. Analyticity here is in the full parameter and chart point.
private theorem genLocal_read {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (i j : K5Chart) (μ : H1PassiveParameterV1 k) (y : P9Pt)
    (hp : μ.1 ∈ B.nearby) (ht : μ.2 ∈ closedBall (0 : ℂ) B.Tc)
    (hy : y ∈ (B.ray μ.1 μ.2).2.1 i j) :
    let F := fun (i j : K5Chart) (ν : H1PassiveParameterV1 k) => storedPoint (B.Y ν.1 ν.2) i j
    let c := fun (ν : H1PassiveParameterV1 k) => B.Y ν.1 ν.2 (.multiplier i j false)
    AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt => F i j x.1 x.2) (μ,y) ∧
      AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (μ,y) ∧
      c μ y ≠ 0 ∧ F i j μ y ∈ (B.ray μ.1 μ.2).2.1 j i ∧
      F j i μ (F i j μ y) = y ∧
      ∀ v : P9Pt, p81ContactForm (F i j μ y) (fderiv ℂ (F i j μ) y v) =
        c μ y * p81ContactForm y v := by
  intro F c
  obtain ⟨hLaunch, _, _, _, _, _, _, _, hCoc⟩ := hB
  obtain ⟨_, hBuffer, _, _, _, hStored, _, _, hNormalize⟩ := hLaunch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCore⟩ := hBuffer
  obtain ⟨_, _, hChart, _, hGeom, _, _, _, hRay, _⟩ := hNormalize μ.1 hp μ.2 ht
  have hBack := (hCoc.2.2.2.2.1 μ.1 hp μ.2 ht).2.1 i j y hy
  have hAt := hGeom.2.2.2.2.2.2.2.1
  have hRead := hGeom.2.2.2.2.2.2.2.2.2
  have hSwap : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt =>
      (x.1.1, x.1.2, x.2)) (μ,y) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  refine ⟨?_, ?_, left_ne_zero_of_mul_eq_one (hRead i j y hy).2.2.1,
    hBack.1, hBack.2.1, ?_⟩
  · refine AnalyticAt.pi fun d => ?_
    have h := hStored (.contact i j d)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.contact i j d))
      (fun p ε => B.Y p ε (.contact i j d)) at h
    exact (h (μ.1, μ.2, y) ⟨hp,ht,(hCore (.contact i j d)).2.2.1
      ((hGeom.2.1 i j d hy).1)⟩).comp_of_eq hSwap rfl
  · have h := hStored (.multiplier i j false)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.multiplier i j false))
      (fun p ε => B.Y p ε (.multiplier i j false)) at h
    exact (h (μ.1, μ.2, y) ⟨hp,ht,(hCore (.multiplier i j false)).2.2.1
      (hGeom.2.2.2.1 i j false hy)⟩).comp_of_eq hSwap rfl
  · intro v
    let S := B.ray μ.1 μ.2
    have hC := hRay.1.1.2.1.2.2.2.2 i j y hy v
    have hMap := hAt.2.2.2.2.1 i j hy
    have he : S.2.2.1 i j =ᶠ[𝓝 y] F i j μ :=
      eventually_of_mem ((hAt.2.1 i j).1.mem_nhds hy) (fun z hz => (hRead i j z hz).1)
    rw [hChart.1 i y ((hAt.2.1 i j).2 hy), hChart.1 j _ ((hAt.2.1 j i).2 hMap),
      (hRead i j y hy).1, (hRead i j y hy).2.1, he.fderiv_eq] at hC
    exact hC


set_option maxHeartbeats 700000 in
private theorem genLocal_edge (pull : T_9_12_coordinate_to_family_transport_v1)
    (pack : T_9_12_reparameterized_edges_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (i j : K5Chart) (M : Set (ℂ × GenerationParam k)) (S V : Set F1PhasePt)
    (op : ℂ × GenerationParam k → F1ZSym → F1ZSym) :
    let E := ℂ × GenerationParam k
    let f := fun μ : E => f1ContactSymplect (storedPoint (B.Y μ.2 μ.1) i j)
      (B.Y μ.2 μ.1 (.multiplier i j false))
    IsOpen M → IsOpen S → f1IsConic S → S ⊆ f1ConicSector →
    IsOpen V → f1IsConic V → V ⊆ f1ConicSector →
    (∀ μ ∈ M, μ.2 ∈ B.nearby ∧ μ.1 ∈ closedBall (0 : ℂ) B.Tc) →
    (∀ μ ∈ M, ∀ q ∈ V, f1PhaseToContact q ∈ (B.ray μ.2 μ.1).2.1 i j ∧ f μ q ∈ S) →
    (∀ μ ∈ M, f1IsSheafLocalOpMap S V (op μ) (f μ)) →
    H4JointAnalyticOpTransportV1 M S V op →
    h912ForwardEdgeV1 M S V f op ∧
    ∀ {n : ℕ} (π : H1PassiveParameterV1 n → E) (Δ : Set (H1PassiveParameterV1 n)),
      IsOpen Δ → AnalyticOnNhd ℂ π Δ → MapsTo π Δ M →
      h912ForwardEdgeV1 Δ S V (fun p => f (π p)) (fun p => op (π p)) := by
  intro E f hM hS hSc hSecS hV hVc hSecV hDisk hActual hLocal hTransport
  let H := H1PassiveParameterV1 k
  let e := ContinuousLinearEquiv.prodComm ℂ (GenerationParam k) ℂ
  let N := e ⁻¹' M
  have hN : IsOpen N := hM.preimage e.continuous
  let F (p : H) := storedPoint (B.Y p.1 p.2) i j
  let G (p : H) := storedPoint (B.Y p.1 p.2) j i
  let c (p : H) := B.Y p.1 p.2 (.multiplier i j false)
  let f' (p : H) := f1ContactSymplect (F p) (c p)
  let g (p : H) := op (e p)
  have read (p : H) (hp : p ∈ N) (y : P9Pt) (hy : y ∈ (B.ray p.1 p.2).2.1 i j) :=
    genLocal_read hB i j p y (hDisk (e p) hp).1 (hDisk (e p) hp).2 hy
  have contact : ∀ p ∈ N, ∀ q ∈ V,
      let y := f1PhaseToContact q
      ∃ (Z : Set H) (r : ℝ),
        IsOpen Z ∧ p ∈ Z ∧ Z ⊆ N ∧ 0 < r ∧
        AnalyticOnNhd ℂ (fun x : H × P9Pt => F x.1 x.2) (Z ×ˢ ball y r) ∧
        AnalyticOnNhd ℂ (fun x : H × P9Pt => G x.1 x.2) (Z ×ˢ ball (F p y) r) ∧
        AnalyticOnNhd ℂ (fun x : H × P9Pt => c x.1 x.2) (Z ×ˢ ball y r) ∧
        c p y ≠ 0 ∧
        (∀ ν ∈ Z, ∀ z ∈ ball y r, ∀ v : P9Pt,
          p81ContactForm (F ν z) (fderiv ℂ (F ν) z v) = c ν z * p81ContactForm z v) ∧
        (∀ᶠ x : H × P9Pt in 𝓝 (p,y), G x.1 (F x.1 x.2) = x.2) ∧
        (∀ᶠ x : H × P9Pt in 𝓝 (p,F p y), F x.1 (G x.1 x.2) = x.2) := by
    intro p hp q hq y
    have hq0 : q.2 0 ≠ 0 := hSecV hq
    have ht : Continuous (fun z => f1ContactToPhase z (q.2 0)) :=
      pull912_f1ContactToPhase_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp (hV.preimage ht) y
      (by rwa [mem_preimage, show f1ContactToPhase y (q.2 0) = q from
        pull912_contactToPhase_phaseToContact hq0])
    have actual (ν : H) (hν : ν ∈ N) (z : P9Pt) (hz : z ∈ ball y s) :
        z ∈ (B.ray ν.1 ν.2).2.1 i j := by
      have h := (hActual (e ν) hν _ (hsub hz)).1
      rwa [pull912_phaseToContact_contactToPhase _ hq0] at h
    have atPoint := read p hp y (actual p hp y (mem_ball_self hs))
    have rev := (genLocal_read hB j i p (F p y) (hDisk (e p) hp).1
      (hDisk (e p) hp).2 atPoint.2.2.2.1).1
    have hleft : ∀ᶠ x : H × P9Pt in 𝓝 (p,y), G x.1 (F x.1 x.2) = x.2 :=
      eventually_of_mem ((hN.prod Metric.isOpen_ball).mem_nhds
        (show (p,y) ∈ N ×ˢ ball y s from ⟨hp,mem_ball_self hs⟩))
        (fun x hx => (read x.1 hx.1 x.2 (actual x.1 hx.1 x.2 hx.2)).2.2.2.2.1)
    let fwd := fun x : H × P9Pt => (x.1,F x.1 x.2)
    let back := fun x : H × P9Pt => (x.1,G x.1 x.2)
    have hright := genLocal_right (f := fwd) (g := back) (x := (p,y))
      (analyticAt_fst.prod atPoint.1) (analyticAt_fst.prod rev)
      (hleft.mono fun _ he => Prod.ext rfl he)
    obtain ⟨t,ht',hRev⟩ := Metric.mem_nhds_iff.mp rev.eventually_analyticAt
    let Z := N ∩ ball p t
    let r := min s t
    have hr := lt_min hs ht'
    have little : ball y r ⊆ ball y s := ball_subset_ball (min_le_left _ _)
    refine ⟨Z,r,hN.inter isOpen_ball,⟨hp,mem_ball_self ht'⟩,inter_subset_left,hr,
      fun x hx => (read x.1 hx.1.1 x.2 (actual x.1 hx.1.1 x.2 (little hx.2))).1,
      ?_, fun x hx => (read x.1 hx.1.1 x.2 (actual x.1 hx.1.1 x.2 (little hx.2))).2.1,
      atPoint.2.2.1, fun ν hν z hz =>
        (read ν hν.1 z (actual ν hν.1 z (little hz))).2.2.2.2.2, hleft,
      hright.mono fun _ he => congrArg Prod.snd he⟩
    intro x hx
    apply hRev
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hx.1.2, lt_of_lt_of_le (Metric.mem_ball.mp hx.2) (min_le_right _ _)⟩
  have edge : h912ForwardEdgeV1 N S V f' g := by
    refine pull.2.1 N S V F G c g hN hS hSc hSecS hV hVc hSecV contact ?_
      (fun p _ q _ _ ht => pull912_f1ContactSymplect_homog (F p) (c p) q ht)
      (fun p hp q hq => (hActual (e p) hp q hq).2)
      (fun p hp => hLocal (e p) hp) ?_
    · rintro ⟨p,q⟩ ⟨hp,hq⟩
      have h := read p hp _ (hActual (e p) hp q hq).1
      have hSec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
      have hpc : ContinuousAt f1PhaseToContact q :=
        (pull912_f1PhaseToContact_contOn q (hSecV hq)).continuousAt (hSec.mem_nhds (hSecV hq))
      have ht : ContinuousAt (fun x : H × F1PhasePt => (x.1, f1PhaseToContact x.2)) (p,q) :=
        continuousAt_fst.prodMk (hpc.comp' (f := Prod.snd) (x := (p,q)) continuousAt_snd)
      exact (pull912_f1ContactToPhase_cont.continuousAt.comp
        ((h.1.continuousAt.comp_of_eq ht rfl).prodMk
          (((h.2.1.continuousAt.comp_of_eq ht rfl).inv₀ h.2.2.1).mul
            (((continuous_apply 0).comp continuous_snd).continuousAt.comp continuousAt_snd)))).continuousWithinAt
    · intro l
      have hcoord := pull.1 e.symm M N S 0 _ hM (fun x _ => e.symm.analyticAt x)
        (fun x hx => by change e (e.symm x) ∈ M; rwa [e.apply_symm_apply])
        (pull912_f4_coordY hN hS hSc l)
      exact pull.1 e N M V 0 _ hN (fun x _ => e.analyticAt x) (fun _ hx => hx)
        (hTransport 0 _ hcoord)
  refine ⟨pack.1 e.symm M N S V f' g hM ?_ edge, ?_⟩
  · intro x hx
    change e (e.symm x) ∈ M
    rwa [e.apply_symm_apply]
  · intro n π Δ ho hπ hm
    exact pull.2.2 N S V F G c g (fun p => e.symm (π p)) Δ hSecS hSecV contact edge ho
      (fun p hp => (e.symm.analyticAt (π p)).comp (hπ p hp))
      (fun p hp => by change e (e.symm (π p)) ∈ M; rw [e.apply_symm_apply]; exact hm hp)


-- Shrink at the given phase, then saturate only the phase factor.
private theorem genLocal_window {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {S U : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {op : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 M S U f op)
    {p : E} (hp : p ∈ M) {q : F1PhasePt} {X V : Set F1PhasePt}
    (hX : IsOpen X) (hXc : f1IsConic X) (hXS : X ⊆ S) (hqX : f p q ∈ X)
    (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hq : q ∈ V) :
    ∃ (Δ : Set E) (Y : Set F1PhasePt),
      IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ M ∧ IsOpen Y ∧ f1IsConic Y ∧ q ∈ Y ∧ Y ⊆ V ∧
      (∀ ν ∈ Δ, MapsTo (f ν) Y X) ∧ h912ForwardEdgeV1 Δ X Y f op := by
  let A := fun x : E × F1PhasePt => f x.1 x.2
  have ho : IsOpen ((M ×ˢ V) ∩ A ⁻¹' X) :=
    (h.cont.mono (prod_mono Subset.rfl hVU)).isOpen_inter_preimage (h.paramOpen.prod hV) hX
  obtain ⟨Δ,T,hΔ,hT,hpΔ,hqT,hm⟩ := isOpen_prod_iff.mp ho p q ⟨⟨hp,hq⟩,hqX⟩
  have hΔM : Δ ⊆ M := fun μ hμ => (@hm (μ,q) ⟨hμ,hqT⟩).1.1
  let Y := {z : F1PhasePt | ∃ t : ℂ, t ≠ 0 ∧ (z.1,t • z.2) ∈ T}
  have hY : IsOpen Y := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨t,ht,hz⟩
    have hc : Continuous (fun x : F1PhasePt => (x.1,t • x.2)) :=
      by fun_prop
    exact mem_of_superset ((hT.preimage hc).mem_nhds (show z ∈ (fun x : F1PhasePt => (x.1,t • x.2)) ⁻¹' T from hz)) (fun _ hx => ⟨t,ht,hx⟩)
  have hYc : f1IsConic Y := by
    rintro z ⟨t,ht,hz⟩ b hb
    exact ⟨t / b,div_ne_zero ht hb,by simpa only [smul_smul, div_mul_cancel₀ _ hb] using hz⟩
  have hYV : Y ⊆ V := by
    rintro z ⟨t,ht,hz⟩
    have hv := (@hm (p,(z.1,t • z.2)) ⟨hpΔ,hz⟩).1.2
    simpa only [inv_smul_smul₀ ht] using hVc _ hv t⁻¹ (inv_ne_zero ht)
  have hYU := hYV.trans hVU
  have hMap (μ) (hμ : μ ∈ Δ) : MapsTo (f μ) Y X := by
    rintro z hz
    obtain ⟨t,ht,hzt⟩ := (show ∃ t : ℂ, t ≠ 0 ∧ (z.1,t • z.2) ∈ T from hz)
    have hx : f μ (z.1, t • z.2) ∈ X := (@hm (μ,(z.1,t • z.2)) ⟨hμ,hzt⟩).2
    rw [h.homog μ (hΔM hμ) z (hYU hz) t ht] at hx
    simpa only [inv_smul_smul₀ ht] using hXc _ hx t⁻¹ (inv_ne_zero ht)
  refine ⟨Δ,Y,hΔ,hpΔ,hΔM,hY,hYc,⟨1,one_ne_zero,by simpa using hqT⟩,hYV,hMap,
    hΔ,hX,hXc,hY,hYc,h.cont.mono (prod_mono hΔM hYU),
    fun μ hμ z hz => h.homog μ (hΔM hμ) z (hYU hz),hMap,?_,?_⟩
  · intro μ hμ X' Y' hX' hcX hsX hY' hcY hsY
    exact h.sheaf μ (hΔM hμ) X' Y' hX' hcX (hsX.trans hXS) hY' hcY (hsY.trans hYU)
  · intro Δ' X' Y' hΔ' hs hX' hcX hsX hY' hcY hsY
    exact h.transport Δ' X' Y' hΔ' (hs.trans hΔM) hX' hcX (hsX.trans hXS)
      hY' hcY (hsY.trans hYU)

private theorem genLocal_jets (jet : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Δ : Set E} {Y : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Δ Y P) (hEq : ∀ μ ∈ Δ, f1ZEqOn Y (P μ) (Q μ)) :
    h912SymbolEquationV1 m Δ Y P Q := by
  refine ⟨hEq, hP, gen912_f4_congr hP hEq, ?_⟩
  intro d n z hz
  exact (jet (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (sq912_family_piece_analyticOnNhd hP.1 d z hz)
    (eventually_of_mem ((hP.1.1.prod hP.1.2.1).mem_nhds hz)
      (fun x hx => hEq x.1 hx.1 d x.2 hx.2))


set_option maxHeartbeats 1200000 in
/-- Obtain coordinate images from the selected parent descent and use
its own sheaf map after interchanging amplitude and passive parameters.
No regularity of the selection of refinements enters the argument. -/
theorem S_9_12_generated_local_transport_v1_projective_v1_v1
    (gen : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (pack : T_9_12_reparameterized_edges_v1)
    (jet : T_h_5_finite_analytic_jets_v1) : T_9_12_generated_local_transport_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M tube U A Φ Ψ H b φ f law
  obtain ⟨hΩ,hRet,hΩB,hOne,hμ,hCore,_,_,hDes,hActual,hLocal,hTransport,_,hAt⟩ :=
    gen src a ha u v
  obtain ⟨_,_,_,_,_,_,hBound,_,_,_,_,_,hEq,_⟩ := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨_,_,_,_,_,_,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hRe : v.Re < B.Tc := by
    have he : B.Tc = u.Tc := hTc
    rw [he]
    exact (lt_mul_of_one_lt_left (lt_trans zero_lt_one v.e_lt) v.s_lt).trans v.prod_lt
  have edges (i j : K5Chart) :
      h912ForwardEdgeV1 M (U j) (D.O_par i j) (f i j) (D.op i j) ∧
      (∀ {ℓ : ℕ} (π : H1PassiveParameterV1 ℓ → E) (Δ : Set (H1PassiveParameterV1 ℓ)),
        IsOpen Δ → AnalyticOnNhd ℂ π Δ → MapsTo π Δ M →
        h912ForwardEdgeV1 Δ (U j) (D.O_par i j) (fun p => f i j (π p))
          (fun p => D.op i j (π p))) ∧
      ∀ Δ X Y, IsOpen Δ → Δ ⊆ M → IsOpen X → f1IsConic X → X ⊆ U j →
        IsOpen Y → f1IsConic Y → Y ⊆ D.O_par i j →
        (∀ μ ∈ Δ, MapsTo (f i j μ) Y X) → law i j Δ X Y := by
    obtain ⟨ho,hc⟩ := hBound.2.2.2.2.1.1 j
    have hSec := hBound.2.2.2.2.2.1
    obtain ⟨_,_,hBig,_,_,_,_,_,_,_,hMid,_,_,hTgt,hV,hVc,hPar,_⟩ := hBound.2.2.2.2.2.2.1 i j
    have hVS := hPar.trans (hTgt.trans (hMid.trans (hBig.trans (hSec i))))
    have hAct (μ : E) (hm : μ ∈ M) (q : F1PhasePt) (hq : q ∈ D.O_par i j) :
        f1PhaseToContact q ∈ (B.ray μ.2 μ.1).2.1 i j ∧ f i j μ q ∈ U j := by
      have he := hActual i j 1 hOne μ hm q hq
      rw [one_mul] at he
      exact ⟨he.1,he.2.1⟩
    obtain ⟨edge,proj⟩ := genLocal_edge (B := B) pull pack hNorm i j M (U j) (D.O_par i j)
      (D.op i j) hDes.2.1 ho hc (hSec j) hV hVc hVS
      (fun _ hm => ⟨hΩB hm.2, ball_subset_closedBall (ball_subset_ball hRe.le hm.1)⟩)
      hAct (hLocal i j) (hTransport i j)
    refine ⟨edge,proj,?_⟩
    intro Δ X Y hΔ hs hX hXc hXS hY hYc hYS hMaps m F hF
    refine genLocal_jets jet (edge.transport Δ X Y hΔ hs hX hXc hXS hY hYc hYS hMaps m F hF) ?_
    intro ν hν
    exact hEq i j ν (hs hν) X Y hX hXc hXS hY hYc hYS (hMaps ν hν) m (F ν)
      (gen912_f4_at_param hF hν)
  refine ⟨hΩ,hRet,hμ,fun i j => ⟨(hCore i j).1,(hCore i j).2,edges i j⟩,?_⟩
  intro p hp out O μ
  obtain ⟨C₀,_,n,C₁,ref,ref',_,_,_,_,hSky,hRef,hRef',hInd,_,_,_,_,_,_,_,_,_,_,_,
    hUS,hOS,_,_,_,hPhase,hOp,_,_,_,hAll,_⟩ := hAt p hp
  let r := ref ∘ ref'
  refine ⟨C₀,n,C₁,ref,ref',hSky,hRef,hRef',hInd,?_,?_⟩
  · filter_upwards [hAll] with x hx
    intro α β z
    exact ⟨(hx α β z).1,fun t ht i j hi hj =>
      ((hx α β z).2.2 t ht i j j j hi hj hj hj).1⟩
  intro i j
  refine ⟨hUS j,hOS i j,hPhase i j,hOp i j,?_⟩
  intro q hq X V hX hXc hx hqX hV hVc hv hqV
  have hx' : X ⊆ U (r j) := hx.trans (hUS j)
  have hv' : V ⊆ D.O_par (r i) (r j) := hv.trans ((hOS i j).trans (hCore _ _).2)
  have he : f1ContactSymplect (O.phiY i j) (O.cY i j) q = f (r i) (r j) μ q :=
    hPhase i j hq
  rw [he] at hqX
  obtain ⟨edge,_,hLaw⟩ := edges (r i) (r j)
  obtain ⟨Δ,Y,hΔ,hpΔ,hΔM,hY,hYc,hqY,hYV,hMap,subedge⟩ :=
    genLocal_window edge (hμ p hp) hX hXc hx' hqX hV hVc hv' hqV
  have hL := hLaw Δ X Y hΔ hΔM hX hXc hx' hY hYc (hYV.trans hv') hMap
  refine ⟨Δ,Y,hΔ,hpΔ,hΔM,hY,hYc,hqY,hYV,hMap,subedge,hL,?_⟩
  intro m F hF
  have heq : O.phiOp i j = D.op (r i) (r j) μ := hOp i j
  rw [heq]
  exact (hL m F hF).1 μ hpΔ

end ProjectiveTwistorEinsteinGerms.Cards
end
