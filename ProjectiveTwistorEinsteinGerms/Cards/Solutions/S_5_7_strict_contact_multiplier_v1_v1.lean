module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_jet_on_saved_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_jet_pullback_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_jet_pullback_eq_of_point_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_k5_alpha_fderiv_jet1_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_7_strict_contact_multiplier_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

private class ContactMultHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_moser_local_moving_contact_v1 [h : ContactMultHyp T_5_moser_local_moving_contact_v1] : T_5_moser_local_moving_contact_v1 := h.out
private abbrev C_5_1_point_jet_on_saved_inverse [h : ContactMultHyp T_5_1_point_jet_on_saved_inverse] : T_5_1_point_jet_on_saved_inverse := h.out
private abbrev C_5_flat_charts_contact [h : ContactMultHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : ContactMultHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_1_jet_pullback_comp_outer [h : ContactMultHyp T_5_1_jet_pullback_comp_outer] : T_5_1_jet_pullback_comp_outer := h.out
private abbrev C_5_1_jet_pullback_eq_of_point_germ [h : ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] : T_5_1_jet_pullback_eq_of_point_germ := h.out
private abbrev C_6_3_to5_k5_alpha_fderiv_jet1_comp [h : ContactMultHyp T_6_3_to5_k5_alpha_fderiv_jet1_comp] : T_6_3_to5_k5_alpha_fderiv_jet1_comp := h.out
private abbrev C_5_ft14_step_optical_ode_v1 [h : ContactMultHyp T_5_ft14_step_optical_ode_v1] : T_5_ft14_step_optical_ode_v1 := h.out
private abbrev C_6_jet_multivariate_comp_inner [h : ContactMultHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := h.out
private abbrev C_6_jet_trunc_residue [h : ContactMultHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out

private theorem strict_jetLift_algebraMap (N : ℕ) (c ε : ℂ) :
    jetLift N (algebraMap ℂ (JetAlgebra N) c) ε = c := by
  unfold jetLift coefficientPolynomial
  change (AdjoinRoot.modByMonicHom (vanishingPolynomial_monic N)
    (AdjoinRoot.mk (vanishingPolynomial N) (Polynomial.C c))).eval ε = c
  rw [AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).2]
  · exact Polynomial.eval_C
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by
      rw [vanishingPolynomial, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.2 (Nat.succ_pos N))

private theorem cfm_k5Alpha_reeb (z : P9Pt) :
    k5Alpha z (Pi.single 0 1) = 1 := by
  simp [k5Alpha]

private theorem cfm_k5GenIdeal_analyticOnNhd {d : ℕ} {S : Finset (Fin d)}
    {W : Set (Fin d → ℂ)} (hW : IsOpen W) :
    ∀ {n : ℕ} {h : (Fin d → ℂ) → ℂ}, h ∈ k5GenIdeal S W n → AnalyticOnNhd ℂ h W
  | 0, _, hh => hh
  | n + 1, h, ⟨f, hf, heq⟩ => by
    have hsum : AnalyticOnNhd ℂ (fun x : Fin d → ℂ => ∑ i ∈ S, x i * f i x) W := by
      intro x hx
      refine Finset.analyticAt_fun_sum S fun i hi => ?_
      exact ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt x).fun_mul
        (cfm_k5GenIdeal_analyticOnNhd hW (hf i hi) x hx)
    intro x hx
    exact (hsum x hx).congr (Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy => (heq hy).symm)

/-- Every function in the cubic gauge `k5CubicGauge U` is analytic at every point of `U`. -/
private theorem k5CubicGauge_analyticAt {U : Set P9Pt} {h : P9Pt → ℂ} (hh : h ∈ k5CubicGauge U)
    {x : P9Pt} (hx : x ∈ U) : AnalyticAt ℂ h x := by
  obtain ⟨W, hWopen, hxW, _, hgen⟩ := hh x hx
  exact cfm_k5GenIdeal_analyticOnNhd hWopen hgen x hxW

/-- Joint analyticity of the spatial Fréchet derivative of a jointly analytic map in `(ε, w)`. -/
private theorem strict_spatial_fderiv_analyticAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Φ : ℂ × E → F} {p₀ : ℂ × E} (hΦ : AnalyticAt ℂ Φ p₀) (u : E) :
    AnalyticAt ℂ (fun p : ℂ × E => fderiv ℂ (fun w => Φ (p.1, w)) p.2 u) p₀ := by
  let ev : (ℂ × E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F ((0 : ℂ), u)
  have hlin : AnalyticAt ℂ (fun p : ℂ × E => fderiv ℂ Φ p ((0 : ℂ), u)) p₀ :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ Φ) (ev.analyticAt _) hΦ.fderiv
  refine hlin.congr ?_
  filter_upwards [hΦ.eventually_analyticAt] with p hp
  have hcomp := hp.differentiableAt.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have hfd : fderiv ℂ (fun w => Φ (p.1, w)) p.2 = _ := hcomp.fderiv
  rw [hfd]
  rfl

/-- Joint analyticity of `k5Alpha (Φ p) (D_w Φ(p) u)` for a jointly analytic point map `Φ`. -/
private theorem strict_k5Alpha_spatial_fderiv_analyticAt {Φ : ℂ × P9Pt → P9Pt} {p₀ : ℂ × P9Pt}
    (hΦ : AnalyticAt ℂ Φ p₀) (u : P9Pt) :
    AnalyticAt ℂ (fun p : ℂ × P9Pt =>
      k5Alpha (Φ p) (fderiv ℂ (fun w => Φ (p.1, w)) p.2 u)) p₀ := by
  have hd := strict_spatial_fderiv_analyticAt hΦ u
  have hΦc : ∀ m : Fin 5, AnalyticAt ℂ (fun p : ℂ × P9Pt => Φ p m) p₀ := fun m =>
    AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Φ)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hΦ
  have hdc : ∀ m : Fin 5, AnalyticAt ℂ (fun p : ℂ × P9Pt =>
      fderiv ℂ (fun w => Φ (p.1, w)) p.2 u m) p₀ := fun m =>
    AnalyticAt.comp (g := fun w : P9Pt => w m)
      (f := fun p : ℂ × P9Pt => fderiv ℂ (fun w => Φ (p.1, w)) p.2 u)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hd
  unfold k5Alpha
  exact ((hdc 0).fun_add ((hΦc 2).fun_mul (hdc 1))).fun_add ((hΦc 3).fun_mul (hdc 4))

/-- M2-1a: `strictContactMultiplier C` is jointly analytic in `(ε, z)` at `(0, z)` for every
`z ∈ C.overlap i j`. -/
private theorem strictContactMultiplier_analyticAt [ContactMultHyp T_5_moser_local_moving_contact_v1] {N : ℕ} (C : GenerationStage N)
    (hFin : IsFiniteContactStage C) (i j : K5Chart) {z : P9Pt} (hz : z ∈ C.overlap i j) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => strictContactMultiplier C v.1 i j v.2) (0, z) :=
  strict_k5Alpha_spatial_fderiv_analyticAt
    ((C_5_moser_local_moving_contact_v1.1 C hFin).1 i j 0 z hz) (Pi.single 0 1)

/-- M2-1b: At `ε = 0`, `strictContactMultiplier C` agrees with `k5Multiplier`. -/
private theorem strictContactMultiplier_zero_eq [ContactMultHyp T_5_flat_charts_contact] {N : ℕ} (C : GenerationStage N)
    (hFin : IsFiniteContactStage C) (i j : K5Chart) {z : P9Pt} (hz : z ∈ C.overlap i j)
    (hzk5 : z ∈ k5Overlap i j)
    (hflat : ∀ w ∈ C.overlap i j, ft4PolyTransition C.point 0 i j w = k5Transition i j w) :
    strictContactMultiplier C 0 i j z = k5Multiplier i j z := by
  have hev : (fun w => ft4PolyTransition C.point 0 i j w) =ᶠ[𝓝 z] k5Transition i j :=
    Filter.eventually_of_mem ((hFin.2.1 i j).1.mem_nhds hz) hflat
  unfold strictContactMultiplier
  rw [hflat z hz, hev.fderiv_eq (𝕜 := ℂ),
    (C_5_flat_charts_contact.1 i j z hzk5).2 (Pi.single 0 1), cfm_k5Alpha_reeb, mul_one]

/-- Every polynomial transition `finitePointPolynomial C i j` of a log-generated finite contact
stage satisfies `ContactPointJetOn N` on `C.overlap i j` (all pairs: diagonal, forward, reverse). -/
private theorem contactPointJetOn_of_stage [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation} (C : GenerationStage N)
    (hP : IsGenerationPresentation P) (hFin : IsFiniteContactStage C)
    (hPtLog : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q)
    (hLogAna : ∀ i j m, m < N → ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (hFlat : ∀ i j, ∀ z ∈ C.overlap i j,
      z ∈ k5Overlap i j ∧ ft4PolyTransition C.point 0 i j z = k5Transition i j z) :
    ∀ i j, ContactPointJetOn N (finitePointPolynomial C i j) (C.overlap i j) := by
  have hPres := C_5_moser_local_moving_contact_v1.1 C hFin
  have hFwd : ∀ i j, P.independent i j →
      ContactPointJetOn N (finitePointPolynomial C i j) (C.overlap i j) := by
    intro i j hind x hx
    have hx_k5 : x ∈ k5Overlap i j := (hFlat i j x hx).1
    have htr_in : k5Transition i j x ∈ C.overlap j i := by
      rw [← (hFlat i j x hx).2]
      exact (hPres.2.1 i j x hx).1
    have hpt_eq : ∀ y ∈ C.overlap i j, C.point i j y =
        generationPointFromLog N (C.logCoeff i j) i j y :=
      fun y hy => funext fun q => hPtLog i j hind y hy q
    have hmov := C_5_moser_local_moving_contact_v1.2.2 C hFin i j (C.overlap j i)
      (hFin.2.1 j i).1 (fun _ => x) analyticAt_const hx hx_k5 htr_in (hLogAna i j) hpt_eq
    refine ⟨hmov.1, fun v => ?_⟩
    have hv := hmov.2.2 (fun _ => v) analyticAt_const
    rw [C_5_ft14_step_jet_calculus_v1.1.2.2.1] at hv
    exact hv
  intro i j
  by_cases hij : i = j
  · subst hij
    intro x hx
    have hopen : IsOpen (C.overlap i i) := (hFin.2.1 i i).1
    have hid_ev : ∀ ε : ℂ, (fun w => finitePointPolynomial C i i (ε, w)) =ᶠ[𝓝 x] id := fun ε =>
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun w hw => by
        funext d
        have hw_ch : w ∈ C.chart i := by rwa [(hFin.2.2.1 i).1] at hw
        change jetLift N (C.point i i w d) ε = w d
        rw [(hFin.2.2.1 i).2 w hw_ch d, strict_jetLift_algebraMap]
    have hval : ∀ ε : ℂ, finitePointPolynomial C i i (ε, x) = x := fun ε =>
      (hid_ev ε).self_of_nhds
    have hder : ∀ ε : ℂ, fderiv ℂ (fun w => finitePointPolynomial C i i (ε, w)) x =
        ContinuousLinearMap.id ℂ P9Pt := fun ε => by
      rw [(hid_ev ε).fderiv_eq (𝕜 := ℂ), fderiv_id]
    have hpb : ∀ v : P9Pt, contactJetPullback N (finitePointPolynomial C i i)
        (fun _ => x) (fun _ => v) = algebraMap ℂ (JetAlgebra N) (k5Alpha x v) := fun v => by
      unfold contactJetPullback
      simp_rw [hval, hder, ContinuousLinearMap.id_apply]
      exact C_5_ft14_step_jet_calculus_v1.1.2.2.1 N (k5Alpha x v)
    rw [hpb (Pi.single 0 1), cfm_k5Alpha_reeb, map_one]
    exact ⟨isUnit_one, fun v => by rw [hpb v, one_mul]⟩
  · by_cases hind : P.independent i j
    · exact hFwd i j hind
    · have hind' : P.independent j i := by
        have hiff := hP.2.2.1 i j hij
        exact not_not.mp fun h => hind (hiff.2 h)
      refine C_5_1_point_jet_on_saved_inverse N (finitePointPolynomial C j i)
        (finitePointPolynomial C i j) (hFin.2.1 j i).1 (hFwd j i hind')
        (fun x hx => (hPres.2.1 i j x hx).1)
        (fun x hx => hPres.1 i j 0 x hx)
        (fun y hy => hPres.1 j i 0 y hy) ?_
      intro x hx
      refine Filter.eventually_of_mem ((hFin.2.1 i j).1.mem_nhds hx) fun z hz => ?_
      funext d
      show jetTrunc N (fun ε => finitePointPolynomial C j i (ε, finitePointPolynomial C i j (ε, z)) d) =
        jetTrunc N (fun _ => z d)
      rw [(hPres.2.1 i j z hz).2 d, C_5_ft14_step_jet_calculus_v1.1.2.2.1]

/-- M2-2: Finite-jet contact pullback law `φ_{ij}^* α_j ≡ c_{ij} α_i (mod ε^(N+1))` for
`strictContactMultiplier C`. -/
private theorem strictContactMultiplier_pullback_law [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage N) (hP : IsGenerationPresentation P) (hFin : IsFiniteContactStage C)
    (hPtLog : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q)
    (hLogAna : ∀ i j m, m < N → ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (hFlat : ∀ i j, ∀ z ∈ C.overlap i j,
      z ∈ k5Overlap i j ∧ ft4PolyTransition C.point 0 i j z = k5Transition i j z)
    (i j : K5Chart) {z : P9Pt} (hz : z ∈ C.overlap i j) (v : P9Pt) :
    jetTrunc N (fun ε => k5Alpha (ft4PolyTransition C.point ε i j z)
        (fderiv ℂ (fun w => ft4PolyTransition C.point ε i j w) z v)) =
      jetTrunc N (fun ε => strictContactMultiplier C ε i j z * k5Alpha z v) := by
  have hct := (contactPointJetOn_of_stage C hP hFin hPtLog hLogAna hFlat i j z hz).2 v
  have hcA : AnalyticAt ℂ (fun ε => strictContactMultiplier C ε i j z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => strictContactMultiplier C p.1 i j p.2)
      (f := fun ε : ℂ => (ε, z)) (strictContactMultiplier_analyticAt C hFin i j hz)
      (analyticAt_id.prod analyticAt_const)
  rw [C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.1 N hcA analyticAt_const,
    C_5_ft14_step_jet_calculus_v1.1.2.2.1]
  exact hct


/-- M2-3a: On the diagonal `i = j`, `strictContactMultiplier C ε i i z ≡ 1 (mod ε^(N+1))`. -/
private theorem strictContactMultiplier_diag [ContactMultHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} (C : GenerationStage N)
    (hFin : IsFiniteContactStage C) (i : K5Chart) {z : P9Pt} (hz : z ∈ C.chart i) :
    jetTrunc N (fun ε => strictContactMultiplier C ε i i z) = 1 := by
  have hz_ov : z ∈ C.overlap i i := by rwa [(hFin.2.2.1 i).1]
  have hopen : IsOpen (C.overlap i i) := (hFin.2.1 i i).1
  have hid_ev : ∀ ε : ℂ, (fun w => ft4PolyTransition C.point ε i i w) =ᶠ[𝓝 z] id := fun ε =>
    Filter.eventually_of_mem (hopen.mem_nhds hz_ov) fun w hw => by
      funext d
      have hw_ch : w ∈ C.chart i := by rwa [(hFin.2.2.1 i).1] at hw
      change jetLift N (C.point i i w d) ε = w d
      rw [(hFin.2.2.1 i).2 w hw_ch d, strict_jetLift_algebraMap]
  have heq : (fun ε => strictContactMultiplier C ε i i z) = fun _ => 1 := funext fun ε => by
    have hval : ft4PolyTransition C.point ε i i z = z := (hid_ev ε).self_of_nhds
    unfold strictContactMultiplier
    rw [hval, (hid_ev ε).fderiv_eq (𝕜 := ℂ), fderiv_id, ContinuousLinearMap.id_apply]
    simp [k5Alpha]
  rw [heq]
  exact C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.1 N

/-- M2-3b: On triple overlaps, `strictContactMultiplier C` obeys the line-bundle cocycle
`c_{jl}(φ_{ij}) c_{ij} ≡ c_{il} (mod ε^(N+1))`. -/
private theorem strictContactMultiplier_cocycle [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_5_1_jet_pullback_comp_outer] [ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage N) (hP : IsGenerationPresentation P) (hFin : IsFiniteContactStage C)
    (hPtLog : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q)
    (hLogAna : ∀ i j m, m < N → ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (hFlat : ∀ i j, ∀ z ∈ C.overlap i j,
      z ∈ k5Overlap i j ∧ ft4PolyTransition C.point 0 i j z = k5Transition i j z)
    (i j l : K5Chart) {z : P9Pt} (hij : z ∈ C.overlap i j) (hil : z ∈ C.overlap i l)
    (hjl : k5Transition i j z ∈ C.overlap j l) :
    jetTrunc N (fun ε => strictContactMultiplier C ε j l (ft4PolyTransition C.point ε i j z) *
        strictContactMultiplier C ε i j z) =
      jetTrunc N (fun ε => strictContactMultiplier C ε i l z) := by
  have hPres := C_5_moser_local_moving_contact_v1.1 C hFin
  let F : ℂ × P9Pt → P9Pt := finitePointPolynomial C j l
  let G : ℂ × P9Pt → P9Pt := finitePointPolynomial C i j
  let K : ℂ × P9Pt → P9Pt := finitePointPolynomial C i l
  let H : ℂ × P9Pt → P9Pt := fun p => F (p.1, G p)
  have hG0 : G (0, z) ∈ C.overlap j l := by
    change ft4PolyTransition C.point 0 i j z ∈ C.overlap j l
    rwa [(hFlat i j z hij).2]
  have hGA : AnalyticAt ℂ G (0, z) := hPres.1 i j 0 z hij
  have hFA : AnalyticAt ℂ F (0, G (0, z)) := hPres.1 j l 0 (G (0, z)) hG0
  have hKA : AnalyticAt ℂ K (0, z) := hPres.1 i l 0 z hil
  have hHA : AnalyticAt ℂ H (0, z) :=
    AnalyticAt.comp (g := F) (f := fun p : ℂ × P9Pt => (p.1, G p)) hFA (analyticAt_fst.prod hGA)
  have hFct : ContactPointJetOn N F (C.overlap j l) :=
    contactPointJetOn_of_stage C hP hFin hPtLog hLogAna hFlat j l
  have hcomp := (C_5_1_jet_pullback_comp_outer N F G z (hFin.2.1 j l).1 hFct hG0 hGA hFA).2
    (Pi.single 0 1)
  have hG0_cont : ContinuousAt (fun w : P9Pt => G (0, w)) z :=
    (hGA.comp (analyticAt_const.prod analyticAt_id)).continuousAt
  have hgerm : (fun w => jetTruncVec N (fun ε => H (ε, w))) =ᶠ[𝓝 z]
      (fun w => jetTruncVec N (fun ε => K (ε, w))) := by
    have hev1 : ∀ᶠ w in 𝓝 z, w ∈ C.overlap i j := (hFin.2.1 i j).1.mem_nhds hij
    have hev2 : ∀ᶠ w in 𝓝 z, G (0, w) ∈ C.overlap j l :=
      hG0_cont.eventually ((hFin.2.1 j l).1.mem_nhds hG0)
    filter_upwards [hev1, hev2] with w hw1 hw2
    exact (hPres.2.2 i j l w hw1 hw2).2
  have heq := C_5_1_jet_pullback_eq_of_point_germ N H K z (Pi.single 0 1) hHA hKA hgerm
  have hmul_eq : contactJetPullback N F (fun ε => G (ε, z)) (fun _ => Pi.single 0 1) *
      contactJetPullback N G (fun _ => z) (fun _ => Pi.single 0 1) =
      contactJetPullback N K (fun _ => z) (fun _ => Pi.single 0 1) :=
    hcomp.symm.trans heq
  have hc1A : AnalyticAt ℂ (fun ε => strictContactMultiplier C ε j l (ft4PolyTransition C.point ε i j z)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => strictContactMultiplier C p.1 j l p.2)
      (f := fun ε : ℂ => (ε, G (ε, z)))
      (strictContactMultiplier_analyticAt C hFin j l hG0)
      (analyticAt_id.prod (AnalyticAt.comp (g := G) (f := fun ε : ℂ => (ε, z)) hGA
        (analyticAt_id.prod analyticAt_const)))
  have hc2A : AnalyticAt ℂ (fun ε => strictContactMultiplier C ε i j z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => strictContactMultiplier C p.1 i j p.2)
      (f := fun ε : ℂ => (ε, z)) (strictContactMultiplier_analyticAt C hFin i j hij)
      (analyticAt_id.prod analyticAt_const)
  rw [C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.1 N hc1A hc2A]
  exact hmul_eq

/-- Full M2 (`IsStrictSourceContactMultiplier C R`) for any readout `R` whose raw transition is
`ft4PolyTransition C.point` and whose raw multiplier is `strictContactMultiplier C`. -/
private theorem strictContactMultiplier_isStrict [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_flat_charts_contact] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_5_1_jet_pullback_comp_outer] [ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage N) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P) (hFin : IsFiniteContactStage C)
    (hPtLog : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q)
    (hLogAna : ∀ i j m, m < N → ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (hFlat : ∀ i j, ∀ z ∈ C.overlap i j,
      z ∈ k5Overlap i j ∧ ft4PolyTransition C.point 0 i j z = k5Transition i j z)
    (hφ : ∀ ε i j z, (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      ft4PolyTransition C.point ε i j z)
    (hc : ∀ ε i j z, (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) =
      strictContactMultiplier C ε i j z) :
    IsStrictSourceContactMultiplier C R := by
  have hφ1 : ∀ ε i j z, (R.lift.raw ε).2.2.1 i j z = ft4PolyTransition C.point ε i j z := hφ
  have hc1 : ∀ ε i j z, (R.lift.raw ε).2.2.2.2.1 i j z = strictContactMultiplier C ε i j z := hc
  unfold IsStrictSourceContactMultiplier
  dsimp only
  simp_rw [hφ1, hc1]
  refine ⟨fun i j z hz =>
      ⟨strictContactMultiplier_analyticAt C hFin i j hz,
       strictContactMultiplier_zero_eq C hFin i j hz (hFlat i j z hz).1
         (fun w hw => (hFlat i j w hw).2)⟩,
    fun i j z hz v => strictContactMultiplier_pullback_law C hP hFin hPtLog hLogAna hFlat i j hz v,
    fun i z hz => strictContactMultiplier_diag C hFin i hz,
    fun i j l z hij hil hjl =>
      strictContactMultiplier_cocycle C hP hFin hPtLog hLogAna hFlat i j l hij hil hjl⟩

/-- Convenience specialization of `strictContactMultiplier_isStrict` for any `(N + 1)`-stage
satisfying `FT14LightStageGraphHyp` and cubic-gauge logarithm analyticity. -/
private theorem strictContactMultiplier_isStrict_of_graphHyp [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_flat_charts_contact] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_5_1_jet_pullback_comp_outer] [ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ} (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hφ : ∀ ε i j z, (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      ft4PolyTransition C.point ε i j z)
    (hc : ∀ ε i j z, (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) =
      strictContactMultiplier C ε i j z) :
    IsStrictSourceContactMultiplier C R := by
  have hres := C_5_ft14_step_jet_calculus_v1.2.2.2.1 C hP hGraph.1 hGraph.2.1
    hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  exact strictContactMultiplier_isStrict C R hP hGraph.1 hGraph.2.1
    (fun i j m _ y hy => k5CubicGauge_analyticAt (hCG i j (m + 1)) hy)
    (fun i j z hz => ⟨hres.1 i j z hz, hres.2 i j z hz⟩) hφ hc


private theorem s5s_k5AlphaCLM_apply (x v : P9Pt) :
    k5AlphaCLM x v = k5Alpha x v := by
  simp [k5AlphaCLM, k5Alpha]

private theorem s5s_slice_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {x : E} (hF : AnalyticAt ℂ F (0, x)) :
    AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) hF (analyticAt_id.prod analyticAt_const)

private theorem s5s_k5Jet1_analyticAt {G : ℂ × MPt × K5Dir → ℂ} {ε₀ : ℂ} {x₀ : MPt} {q₀ : K5Dir}
    (hG : AnalyticAt ℂ G (ε₀, x₀, q₀)) (m : Fin 5) :
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
      k5Jet1 (fun q => G (v.1, v.2.1, q)) v.2.2 m) (ε₀, x₀, q₀) := by
  have hpd : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
      fderiv ℂ (fun q => G (v.1, v.2.1, q)) v.2.2 (Pi.single s 1)) (ε₀, x₀, q₀) := fun s => by
    let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((0 : MPt), (Pi.single s (1 : ℂ) : K5Dir)))
    have hlin : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
        fderiv ℂ G v ((0 : ℂ), ((0 : MPt), Pi.single s (1 : ℂ)))) (ε₀, x₀, q₀) :=
      AnalyticAt.comp (g := ev) (f := fderiv ℂ G) (ev.analyticAt _) hG.fderiv
    refine hlin.congr ?_
    filter_upwards [hG.eventually_analyticAt] with v hv
    have hcomp := hv.differentiableAt.hasFDerivAt.comp v.2.2
      ((hasFDerivAt_const (𝕜 := ℂ) v.1 v.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℂ) v.2.1 v.2.2).prodMk (hasFDerivAt_id v.2.2)))
    have hfd : fderiv ℂ (fun q => G (v.1, v.2.1, q)) v.2.2 = _ := hcomp.fderiv
    rw [hfd]; rfl
  have hq : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => v.2.2 s) (ε₀, x₀, q₀) := fun s =>
    AnalyticAt.comp (g := fun q : K5Dir => q s) (f := fun v : ℂ × MPt × K5Dir => v.2.2)
      ((ContinuousLinearMap.proj s : K5Dir →L[ℂ] ℂ).analyticAt q₀)
      (analyticAt_snd.comp analyticAt_snd)
  fin_cases m
  · exact hG.fun_sub ((hq 0).fun_mul (hpd 0))
  · exact hpd 0
  · exact hq 0
  · exact (hpd 1).fun_neg
  · exact hq 1

private theorem s5s_fderiv_pi_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {f : E → ι → ℂ} {x v : E} (hf : DifferentiableAt ℂ f x) (m : ι) :
    fderiv ℂ f x v m = fderiv ℂ (fun u => f u m) x v := by
  have h := ((ContinuousLinearMap.proj m : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact (congrArg (fun L => L v) h).symm

private theorem s5s_graph_spatial_deriv_analyticAt {G : ℂ × MPt × K5Dir → ℂ} {p₀ : ℂ × MPt × K5Dir}
    (hG : AnalyticAt ℂ G p₀) (v : MPt) :
    AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir =>
      fderiv ℂ (fun u => G (p.1, u, p.2.2)) p.2.1 v) p₀ := by
  let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (v, (0 : K5Dir)))
  have hlin : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir =>
      fderiv ℂ G p ((0 : ℂ), (v, (0 : K5Dir)))) p₀ :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ G) (ev.analyticAt _) hG.fderiv
  refine hlin.congr ?_
  filter_upwards [hG.eventually_analyticAt] with p hp
  have hcomp := hp.differentiableAt.hasFDerivAt.comp p.2.1
    ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2.1).prodMk
      ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const (𝕜 := ℂ) p.2.2 p.2.1)))
  have hfd : fderiv ℂ (fun u => G (p.1, u, p.2.2)) p.2.1 = _ := hcomp.fderiv
  rw [hfd]; rfl

/-- Core gradient scaling law: on every overlap `z ∈ next.overlap i j`, at the landing point
`y ε = rayPoint ε j (φ ε i j z) 0`, the spatial differential of the chart-`j` scalar graph scales
by `strictContactMultiplier next ε i j z` relative to the chart-`i` scalar graph modulo `ε^(N+2)`. -/
private theorem s5s_grad_scaling [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_6_3_to5_k5_alpha_fderiv_jet1_comp] [ContactMultHyp T_6_jet_multivariate_comp_inner] [ContactMultHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ next.overlap i j) (v : MPt) :
    let φ := ft4PolyTransition next.point
    let y : ℂ → MPt := fun ε => K_base.lift.rayPoint ε j (φ ε i j z) 0
    jetTrunc (N + 1) (fun ε =>
        fderiv ℂ (fun u => K_base.lift.graph ε j u ![(φ ε i j z) 2, (φ ε i j z) 4]) (y ε) v) =
      jetTrunc (N + 1) (fun ε =>
        strictContactMultiplier next ε i j z *
          fderiv ℂ (fun u => K_base.lift.graph ε i u ![z 2, z 4]) (y ε) v) := by
  intro φ y
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀_n := hfit.1
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hrdir hGraph.2.2.2.2.2.1
  have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
  have hz_k5 : z ∈ k5Overlap i j := hres_pt.1 i j z hz
  have hφ0 : φ 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
  have hw_ch : k5Transition i j z ∈ next.chart j := by
    have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
      rw [← hφ0]; funext m; exact (hJC.1.1 (N + 1) _).symm
    exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
  have hw_base : φ 0 i j z ∈ readoutRayBase { next with density := den_pre } K_base j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
  have hy0_in : y 0 ∈ ball (0 : MPt) r_pt_n := by
    change K_base.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n
    rw [hφ0]
    exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_pre } d_pre ft14LightConstBundle K_base
      hGraph hCan hw_ch (mem_ball_self hρ₀)).2
  have hτ0_in : K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n := by
    rw [hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz, mem_ball_zero_iff]
    exact hfit.2.2 i j z hz
  have hqi_norm : ‖(![z 2, z 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 i z hz_ch).1; exact (hfit.2.1 i z hz_ch).2.1]
  have hqj_norm : ‖(![(k5Transition i j z) 2, (k5Transition i j z) 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 j _ hw_ch).1; exact (hfit.2.1 j _ hw_ch).2.1]
  -- Basic analyticities of `φ`, `τ`, `x_i`, `y`
  have hφA : AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 i j p.2) (0, z) :=
    (C_5_moser_local_moving_contact_v1.1 next hGraph.1).1 i j 0 z hz
  have hφ_eps : AnalyticAt ℂ (fun ε => φ ε i j z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 i j p.2) (f := fun ε : ℂ => (ε, z))
      hφA (analyticAt_id.prod analyticAt_const)
  have hτA : AnalyticAt ℂ (fun ε => K_base.lift.hitTime ε i j z) 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀_n, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => K_base.lift.rayPoint p.1 i z p.2 a) (0, t) := fun t ht a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).1 a
  have hyA : ∀ a : Index, AnalyticAt ℂ (fun ε => y ε a) 0 := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × P9Pt × ℂ => K_base.lift.rayPoint p.1 j p.2.1 p.2.2 a)
      (f := fun ε : ℂ => (ε, φ ε i j z, (0 : ℂ)))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
      (analyticAt_id.prod (hφ_eps.prod analyticAt_const))
  let x_iτ : ℂ → MPt := fun ε => K_base.lift.rayPoint ε i z (K_base.lift.hitTime ε i j z)
  have hxiτ_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_iτ ε a) 0 := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => K_base.lift.rayPoint p.1 i z p.2 a)
      (f := fun ε : ℂ => (ε, K_base.lift.hitTime ε i j z))
      (hxi_A _ hτ0_in a) (analyticAt_id.prod hτA)
  -- Landing law `x_i(τ) ≡ y` and `x_i 0 (τ 0) = y 0`
  have hland : ∀ a : Index, jetTrunc (N + 1) (fun ε => x_iτ ε a) = jetTrunc (N + 1) (fun ε => y ε a) := by
    intro a
    have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 a
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL
    exact hL
  have hxiτ_0 : x_iτ 0 = y 0 := funext fun a => by
    have hr := congrArg (residue (N + 1)) (hland a)
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  -- Graph analyticities at `(0, y 0, q_i)` and `(0, y 0, q_j(0))`
  let qi : K5Dir := ![z 2, z 4]
  let qj0 : K5Dir := ![(φ 0 i j z) 2, (φ 0 i j z) 4]
  have hGi3 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => K_base.lift.graph p.1 i p.2.1 p.2.2)
      (0, y 0, qi) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.1 i (y 0) (by rw [hCan.1]; exact hy0_in) qi
      (by rw [hCan.2.1]; exact hqi_norm)
  have hGj3 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => K_base.lift.graph p.1 j p.2.1 p.2.2)
      (0, y 0, qj0) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.1 j (y 0) (by rw [hCan.1]; exact hy0_in) qj0
      (by rw [hCan.2.1]; dsimp only [qj0]; rw [hφ0]; exact hqj_norm)
  -- `J_i(ε, x) := k5Jet1 (G_i ε x) qi`
  let Ji : ℂ × MPt → P9Pt := fun p => k5Jet1 (K_base.lift.graph p.1 i p.2) qi
  have hJiA : AnalyticAt ℂ Ji (0, y 0) :=
    AnalyticAt.pi fun m =>
      AnalyticAt.comp (g := fun p : ℂ × MPt × K5Dir => k5Jet1 (fun q => K_base.lift.graph p.1 i p.2.1 q) p.2.2 m)
        (f := fun p : ℂ × MPt => (p.1, p.2, qi)) (s5s_k5Jet1_analyticAt hGi3 m)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  -- Incidence along ray `i` at `t = τ ε`: `Ji(ε, x_iτ ε) ≡ z`, hence `Ji(ε, y ε) ≡ z` and `Ji(0, y 0) = z`
  have hJi_xiτ : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => Ji (ε, x_iτ ε) m) =
      jetTrunc (N + 1) (fun _ => z m) := by
    intro m
    have hJimA : AnalyticAt ℂ (fun p : ℂ × MPt => Ji p m) (0, y 0) :=
      AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Ji)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hJiA
    have hJimA_τ : AnalyticAt ℂ (fun p : ℂ × MPt => Ji p m)
        (0, K_base.lift.rayPoint 0 i z (K_base.lift.hitTime 0 i j z)) := by
      change AnalyticAt ℂ (fun p : ℂ × MPt => Ji p m) (0, x_iτ 0)
      rw [hxiτ_0]
      exact hJimA
    have hcomp_t : AnalyticAt ℂ (fun p : ℂ × ℂ => Ji (p.1, K_base.lift.rayPoint p.1 i z p.2) m - z m)
        (0, K_base.lift.hitTime 0 i j z) :=
      (AnalyticAt.comp (g := fun p : ℂ × MPt => Ji p m)
        (f := fun p : ℂ × ℂ => (p.1, K_base.lift.rayPoint p.1 i z p.2))
        hJimA_τ
        (analyticAt_fst.prod (AnalyticAt.pi (hxi_A _ hτ0_in)))).fun_sub analyticAt_const
    have h0 := hJC.2.1.2.2.2.2.2.2.2.2.1 (N + 1)
      (fun p : ℂ × ℂ => Ji (p.1, K_base.lift.rayPoint p.1 i z p.2) m - z m)
      (fun ε => K_base.lift.hitTime ε i j z) hcomp_t hτA
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht => by
        have hinc := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.1 t
          (by rw [hCan.2.2.1]; exact ht) m
        rw [hCan.2.2.2.2.2.2.2.2.1] at hinc
        have h1A : AnalyticAt ℂ (fun ε => Ji (ε, K_base.lift.rayPoint ε i z t) m) 0 := by
          have hxt_in : K_base.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt_n :=
            (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_pre } d_pre ft14LightConstBundle K_base
              hGraph hCan hz_ch ht).2
          have hGi_t := hCan.2.2.2.2.2.2.2.2.2.2.1.1 i _ (by rw [hCan.1]; exact hxt_in) qi
            (by rw [hCan.2.1]; exact hqi_norm)
          exact AnalyticAt.comp
            (g := fun p : ℂ × MPt × K5Dir => k5Jet1 (fun q => K_base.lift.graph p.1 i p.2.1 q) p.2.2 m)
            (f := fun ε : ℂ => (ε, K_base.lift.rayPoint ε i z t, qi))
            (s5s_k5Jet1_analyticAt hGi_t m)
            (analyticAt_id.prod ((AnalyticAt.pi fun a => s5s_slice_eps (hxi_A t ht a)).prod analyticAt_const))
        rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) h1A analyticAt_const, hinc, sub_self])
    have h1_τ : AnalyticAt ℂ (fun ε => Ji (ε, x_iτ ε) m) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => Ji p m) (f := fun ε => (ε, x_iτ ε))
        (hxiτ_0.symm ▸ AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Ji)
          ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hJiA)
        (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) h1_τ analyticAt_const] at h0
    exact sub_eq_zero.1 h0
  have hJi_y : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => Ji (ε, y ε) m) =
      jetTrunc (N + 1) (fun _ => z m) := fun m => by
    have hcomp := C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => Ji p m) x_iτ y
      (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hyA)
      (hxiτ_0.symm ▸ AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Ji)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hJiA)
      (funext hland)
    exact hcomp.symm.trans (hJi_xiτ m)
  have hJi0 : Ji (0, y 0) = z := funext fun m => by
    have hr := congrArg (residue (N + 1)) (hJi_y m)
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  -- Define `L(ε, x) = φ ε i j (Ji (ε, x))`, `qj(ε, x) = ![L 2, L 4]`, `R(ε, x) = k5Jet1 (G_j ε x) (qj (ε, x))`
  let L : ℂ × MPt → P9Pt := fun p => φ p.1 i j (Ji p)
  let qj : ℂ × MPt → K5Dir := fun p => ![L p 2, L p 4]
  let R : ℂ × MPt → P9Pt := fun p => k5Jet1 (K_base.lift.graph p.1 j p.2) (qj p)
  have hLA : AnalyticAt ℂ L (0, y 0) :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 i j p.2)
      (f := fun p : ℂ × MPt => (p.1, Ji p)) (hJi0.symm ▸ hφA) (analyticAt_fst.prod hJiA)
  have hqjA : AnalyticAt ℂ qj (0, y 0) := AnalyticAt.pi fun s => by
    fin_cases s
    · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := L)
        ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hLA
    · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := L)
        ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hLA
  have hqj0 : qj (0, y 0) = qj0 := by
    funext s; fin_cases s <;> simp [qj, L, hJi0, qj0]
  have hRA : AnalyticAt ℂ R (0, y 0) := AnalyticAt.pi fun m =>
    AnalyticAt.comp
      (g := fun p : ℂ × MPt × K5Dir => k5Jet1 (fun q => K_base.lift.graph p.1 j p.2.1 q) p.2.2 m)
      (f := fun p : ℂ × MPt => (p.1, p.2, qj p))
      (hqj0.symm ▸ s5s_k5Jet1_analyticAt hGj3 m)
      (analyticAt_fst.prod (analyticAt_snd.prod hqjA))
  -- 5-coordinate graph action law on a neighborhood of `y 0`: `L ≡ R` and `D_x L v ≡ D_x R v`
  have hLR_nhds : ∀ m : Fin 5, ∀ᶠ x in 𝓝 (y 0),
      jetTrunc (N + 1) (fun ε => L (ε, x) m - R (ε, x) m) = 0 := by
    have hJi0_cont : ContinuousAt (fun x : MPt => Ji (0, x)) (y 0) :=
      (hJiA.comp (analyticAt_const.prod analyticAt_id)).continuousAt
    have hev_ball : ∀ᶠ x in 𝓝 (y 0), x ∈ ball (0 : MPt) r_pt_n := isOpen_ball.mem_nhds hy0_in
    have hJi0_in : Ji (0, y 0) ∈ next.overlap i j := by
      rw [hJi0]; exact hz
    have hev_ov : ∀ᶠ x in 𝓝 (y 0), Ji (0, x) ∈ next.overlap i j :=
      hJi0_cont.eventually ((hGraph.1.2.1 i j).1.mem_nhds hJi0_in)
    have hev_LA : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ L (0, x) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
        hLA.eventually_analyticAt
    have hev_RA : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ R (0, x) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
        hRA.eventually_analyticAt
    intro m
    filter_upwards [hev_ball, hev_ov, hev_LA, hev_RA] with x hx_b hx_ov hxL hxR
    have h5 := hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.1 i j x (by rw [hCan.1]; exact hx_b) qi
      (by rw [hCan.2.1]; exact hqi_norm) hx_ov m
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at h5
    have hLxA : AnalyticAt ℂ (fun ε => L (ε, x) m) 0 :=
      s5s_slice_eps (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := L)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hxL)
    have hRxA : AnalyticAt ℂ (fun ε => R (ε, x) m) 0 :=
      s5s_slice_eps (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := R)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hxR)
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hLxA hRxA]
    exact sub_eq_zero.2 h5
  -- Differentiate `L - R ≡ 0` in direction `v` using `ft14j_jetTrunc_fderiv_zero`
  have hdLR_nhds : ∀ m : Fin 5, ∀ᶠ x in 𝓝 (y 0),
      jetTrunc (N + 1) (fun ε => fderiv ℂ (fun u => L (ε, u)) x v m -
        fderiv ℂ (fun u => R (ε, u)) x v m) = 0 := by
    intro m
    have hH_A : AnalyticAt ℂ (fun p : ℂ × MPt => L p m - R p m) (0, y 0) :=
      (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := L)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hLA).fun_sub
      (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := R)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hRA)
    have hfd0 := hJC.2.1.2.2.2.2.2.2.1 (N + 1) (fun p : ℂ × MPt => L p m - R p m) (y 0)
      hH_A (hLR_nhds m) v
    have hev_LA : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ L (0, x) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
        hLA.eventually_analyticAt
    have hev_RA : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ R (0, x) :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
        hRA.eventually_analyticAt
    filter_upwards [hfd0, hev_LA, hev_RA] with x hfx hxL hxR
    rw [← hfx]
    refine hJC.1.2.1 (N + 1) ?_
    have hevL := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
      hxL.eventually_analyticAt
    have hevR := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
      hxR.eventually_analyticAt
    filter_upwards [hevL, hevR] with ε hεL hεR
    have hLm : AnalyticAt ℂ (fun p : ℂ × MPt => L p m) (ε, x) :=
      AnalyticAt.comp (g := fun w : P9Pt => w m) (f := L)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hεL
    have hRm : AnalyticAt ℂ (fun p : ℂ × MPt => R p m) (ε, x) :=
      AnalyticAt.comp (g := fun w : P9Pt => w m) (f := R)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hεR
    have hdiffL : DifferentiableAt ℂ (fun u => L (ε, u)) x :=
      (hεL.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hdiffR : DifferentiableAt ℂ (fun u => R (ε, u)) x :=
      (hεR.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [s5s_fderiv_pi_apply hdiffL m, s5s_fderiv_pi_apply hdiffR m]
    have hL1 : HasFDerivAt (fun u => L (ε, u) m) _ x :=
      hLm.differentiableAt.hasFDerivAt.comp x
        ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
    have hR1 : HasFDerivAt (fun u => R (ε, u) m) _ x :=
      hRm.differentiableAt.hasFDerivAt.comp x
        ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
    have hSub : HasFDerivAt (fun p : ℂ × MPt => L p m - R p m) _ (ε, x) :=
      hLm.differentiableAt.hasFDerivAt.fun_sub hRm.differentiableAt.hasFDerivAt
    rw [hL1.fderiv, hR1.fderiv, hSub.fderiv]
    rfl
  -- Combine `L ≡ R` and `D_x L v ≡ D_x R v` inside `k5Alpha`, then evaluate at `x = y ε`
  let dL : ℂ × MPt → P9Pt := fun p => fderiv ℂ (fun u => L (p.1, u)) p.2 v
  let dR : ℂ × MPt → P9Pt := fun p => fderiv ℂ (fun u => R (p.1, u)) p.2 v
  have hdLA : AnalyticAt ℂ dL (0, y 0) := strict_spatial_fderiv_analyticAt hLA v
  have hdRA : AnalyticAt ℂ dR (0, y 0) := strict_spatial_fderiv_analyticAt hRA v
  have hαL_A : AnalyticAt ℂ (fun p : ℂ × MPt => k5Alpha (L p) (dL p)) (0, y 0) := by
    have hLc := fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := L)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hLA
    have hdLc := fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := dL)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hdLA
    unfold k5Alpha
    exact ((hdLc 0).fun_add ((hLc 2).fun_mul (hdLc 1))).fun_add ((hLc 3).fun_mul (hdLc 4))
  have hαR_A : AnalyticAt ℂ (fun p : ℂ × MPt => k5Alpha (R p) (dR p)) (0, y 0) := by
    have hRc := fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := R)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hRA
    have hdRc := fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := dR)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hdRA
    unfold k5Alpha
    exact ((hdRc 0).fun_add ((hRc 2).fun_mul (hdRc 1))).fun_add ((hRc 3).fun_mul (hdRc 4))
  have hαLR_nhds : ∀ᶠ x in 𝓝 (y 0),
      jetTrunc (N + 1) (fun ε => k5Alpha (L (ε, x)) (dL (ε, x)) - k5Alpha (R (ε, x)) (dR (ε, x))) = 0 := by
    have hev_all : ∀ᶠ x in 𝓝 (y 0),
        (∀ m : Fin 5, jetTrunc (N + 1) (fun ε => L (ε, x) m - R (ε, x) m) = 0) ∧
        (∀ m : Fin 5, jetTrunc (N + 1) (fun ε => dL (ε, x) m - dR (ε, x) m) = 0) ∧
        AnalyticAt ℂ L (0, x) ∧ AnalyticAt ℂ R (0, x) ∧
        AnalyticAt ℂ dL (0, x) ∧ AnalyticAt ℂ dR (0, x) := by
      have h1 : ∀ᶠ x in 𝓝 (y 0), ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => L (ε, x) m - R (ε, x) m) = 0 := by
        rw [Filter.eventually_all]; exact hLR_nhds
      have h2 : ∀ᶠ x in 𝓝 (y 0), ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => dL (ε, x) m - dR (ε, x) m) = 0 := by
        rw [Filter.eventually_all]; exact hdLR_nhds
      have h3 : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ L (0, x) :=
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
          hLA.eventually_analyticAt
      have h4 : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ R (0, x) :=
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
          hRA.eventually_analyticAt
      have h5 : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ dL (0, x) :=
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
          hdLA.eventually_analyticAt
      have h6 : ∀ᶠ x in 𝓝 (y 0), AnalyticAt ℂ dR (0, x) :=
        (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (y 0)).eventually
          hdRA.eventually_analyticAt
      filter_upwards [h1, h2, h3, h4, h5, h6] with x hx1 hx2 hx3 hx4 hx5 hx6
      exact ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
    filter_upwards [hev_all] with x ⟨hL_eq, hdL_eq, hxL, hxR, hxdL, hxdR⟩
    have hLc : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => L (ε, x) m) 0 := fun m =>
      s5s_slice_eps (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := L)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hxL)
    have hRc : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => R (ε, x) m) 0 := fun m =>
      s5s_slice_eps (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := R)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hxR)
    have hdLc : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => dL (ε, x) m) 0 := fun m =>
      s5s_slice_eps (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := dL)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hxdL)
    have hdRc : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => dR (ε, x) m) 0 := fun m =>
      s5s_slice_eps (AnalyticAt.comp (g := fun w : P9Pt => w m) (f := dR)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hxdR)
    have hLeq : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => L (ε, x) m) =
        jetTrunc (N + 1) (fun ε => R (ε, x) m) := fun m =>
      sub_eq_zero.1 ((hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (hLc m) (hRc m)).symm.trans (hL_eq m))
    have hdLeq : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => dL (ε, x) m) =
        jetTrunc (N + 1) (fun ε => dR (ε, x) m) := fun m =>
      sub_eq_zero.1 ((hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (hdLc m) (hdRc m)).symm.trans (hdL_eq m))
    have hαL_x : AnalyticAt ℂ (fun ε => k5Alpha (L (ε, x)) (dL (ε, x))) 0 :=
      ((hdLc 0).fun_add ((hLc 2).fun_mul (hdLc 1))).fun_add ((hLc 3).fun_mul (hdLc 4))
    have hαR_x : AnalyticAt ℂ (fun ε => k5Alpha (R (ε, x)) (dR (ε, x))) 0 :=
      ((hdRc 0).fun_add ((hRc 2).fun_mul (hdRc 1))).fun_add ((hRc 3).fun_mul (hdRc 4))
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hαL_x hαR_x]
    unfold k5Alpha
    rw [hJC.1.2.2.2.2.2.1 (N + 1) ((hdLc 0).fun_add ((hLc 2).fun_mul (hdLc 1))) ((hLc 3).fun_mul (hdLc 4)),
      hJC.1.2.2.2.2.2.1 (N + 1) (hdLc 0) ((hLc 2).fun_mul (hdLc 1)),
      hJC.1.2.2.2.2.2.2.1 (N + 1) (hLc 2) (hdLc 1),
      hJC.1.2.2.2.2.2.2.1 (N + 1) (hLc 3) (hdLc 4),
      hJC.1.2.2.2.2.2.1 (N + 1) ((hdRc 0).fun_add ((hRc 2).fun_mul (hdRc 1))) ((hRc 3).fun_mul (hdRc 4)),
      hJC.1.2.2.2.2.2.1 (N + 1) (hdRc 0) ((hRc 2).fun_mul (hdRc 1)),
      hJC.1.2.2.2.2.2.2.1 (N + 1) (hRc 2) (hdRc 1),
      hJC.1.2.2.2.2.2.2.1 (N + 1) (hRc 3) (hdRc 4),
      hLeq 2, hLeq 3, hdLeq 0, hdLeq 1, hdLeq 4, sub_self]
  have hαLR_y : jetTrunc (N + 1) (fun ε => k5Alpha (L (ε, y ε)) (dL (ε, y ε))) =
      jetTrunc (N + 1) (fun ε => k5Alpha (R (ε, y ε)) (dR (ε, y ε))) := by
    have h0 := hJC.2.1.2.2.2.2.2.2.2.1 (N + 1)
      (fun p : ℂ × MPt => k5Alpha (L p) (dL p) - k5Alpha (R p) (dR p)) y
      (hαL_A.fun_sub hαR_A) hyA hαLR_nhds
    have hLyA : AnalyticAt ℂ (fun ε => k5Alpha (L (ε, y ε)) (dL (ε, y ε))) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => k5Alpha (L p) (dL p)) (f := fun ε => (ε, y ε))
        hαL_A (analyticAt_id.prod (AnalyticAt.pi hyA))
    have hRyA : AnalyticAt ℂ (fun ε => k5Alpha (R (ε, y ε)) (dR (ε, y ε))) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => k5Alpha (R p) (dR p)) (f := fun ε => (ε, y ε))
        hαR_A (analyticAt_id.prod (AnalyticAt.pi hyA))
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hLyA hRyA] at h0
    exact sub_eq_zero.1 h0
  -- Identify RHS `k5Alpha (R (ε, y ε)) (dR (ε, y ε))` with `∂_x G_j(ε, y ε, ![φ 2, φ 4]) v`
  have hRHS_eq : jetTrunc (N + 1) (fun ε => k5Alpha (R (ε, y ε)) (dR (ε, y ε))) =
      jetTrunc (N + 1) (fun ε =>
        fderiv ℂ (fun u => K_base.lift.graph ε j u ![(φ ε i j z) 2, (φ ε i j z) 4]) (y ε) v) := by
    have hev_k3 : (fun ε => k5Alpha (R (ε, y ε)) (dR (ε, y ε))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => fderiv ℂ (fun u => K_base.lift.graph ε j u (qj (ε, y ε))) (y ε) v := by
      have hmap3 : AnalyticAt ℂ (fun ε => (ε, y ε, qj (ε, y ε))) 0 :=
        analyticAt_id.prod ((AnalyticAt.pi hyA).prod
          (AnalyticAt.comp (g := qj) (f := fun ε => (ε, y ε)) hqjA
            (analyticAt_id.prod (AnalyticAt.pi hyA))))
      have hevG := hmap3.continuousAt.eventually (hqj0.symm ▸ hGj3).eventually_analyticAt
      have hevq := (analyticAt_id.prod (AnalyticAt.pi hyA)).continuousAt.eventually
        hqjA.eventually_analyticAt
      filter_upwards [hevG, hevq] with ε hGε hqε
      have hfA : AnalyticAt ℂ (fun p : MPt × K5Dir => K_base.lift.graph ε j p.1 p.2) (y ε, qj (ε, y ε)) :=
        AnalyticAt.comp (g := fun p : ℂ × MPt × K5Dir => K_base.lift.graph p.1 j p.2.1 p.2.2)
          (f := fun p : MPt × K5Dir => (ε, p)) hGε (analyticAt_const.prod analyticAt_id)
      have hψD : DifferentiableAt ℂ (fun u => qj (ε, u)) (y ε) :=
        (hqε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hK3 := C_6_3_to5_k5_alpha_fderiv_jet1_comp hfA hψD v
      rw [s5s_k5AlphaCLM_apply] at hK3
      exact hK3
    rw [hJC.1.2.1 (N + 1) hev_k3]
    have hqj_eq : jetTruncVec (N + 1) (fun ε => qj (ε, y ε)) =
        jetTruncVec (N + 1) (fun ε => ![(φ ε i j z) 2, (φ ε i j z) 4]) := by
      funext s
      have hL_eq : ∀ m : Fin 5, jetTrunc (N + 1) (fun ε => L (ε, y ε) m) =
          jetTrunc (N + 1) (fun ε => φ ε i j z m) := fun m => by
        exact C_6_jet_multivariate_comp_inner (Fin 5) (N + 1) (fun p => φ p.1 i j p.2 m)
          (fun ε => Ji (ε, y ε)) (fun _ => z)
          (AnalyticAt.comp (g := Ji) (f := fun ε => (ε, y ε)) hJiA
            (analyticAt_id.prod (AnalyticAt.pi hyA)))
          analyticAt_const
          (hJi0.symm ▸ AnalyticAt.comp (g := fun w : P9Pt => w m) (f := fun p : ℂ × P9Pt => φ p.1 i j p.2)
            ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hφA)
          (funext hJi_y)
      fin_cases s
      · exact hL_eq 2
      · exact hL_eq 4
    have hF_A : AnalyticAt ℂ (fun p : ℂ × K5Dir =>
        fderiv ℂ (fun u => K_base.lift.graph p.1 j u p.2) (y p.1) v) (0, qj (0, y 0)) :=
      AnalyticAt.comp
        (g := fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun u => K_base.lift.graph p.1 j u p.2.2) p.2.1 v)
        (f := fun p : ℂ × K5Dir => (p.1, y p.1, p.2))
        (hqj0.symm ▸ s5s_graph_spatial_deriv_analyticAt hGj3 v)
        (analyticAt_fst.prod
          ((AnalyticAt.comp (g := y) (f := Prod.fst) (AnalyticAt.pi hyA) analyticAt_fst).prod
            analyticAt_snd))
    have hq_yA : AnalyticAt ℂ (fun ε => qj (ε, y ε)) 0 :=
      AnalyticAt.comp (g := qj) (f := fun ε => (ε, y ε)) hqjA
        (analyticAt_id.prod (AnalyticAt.pi hyA))
    have hq_φA : AnalyticAt ℂ (fun ε => (![(φ ε i j z) 2, (φ ε i j z) 4] : K5Dir)) 0 :=
      AnalyticAt.pi fun s => by
        fin_cases s
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := fun ε => φ ε i j z)
            ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
        · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := fun ε => φ ε i j z)
            ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps
    exact C_6_jet_multivariate_comp_inner (Fin 2) (N + 1)
      (fun p : ℂ × K5Dir => fderiv ℂ (fun u => K_base.lift.graph p.1 j u p.2) (y p.1) v)
      (fun ε => qj (ε, y ε)) (fun ε => ![(φ ε i j z) 2, (φ ε i j z) 4])
      hq_yA hq_φA hF_A hqj_eq
  -- Identify LHS `k5Alpha (L (ε, y ε)) (dL (ε, y ε))` with `c_contact * ∂_x G_i(ε, y ε, qi) v`
  have hLHS_eq : jetTrunc (N + 1) (fun ε => k5Alpha (L (ε, y ε)) (dL (ε, y ε))) =
      jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j z *
        fderiv ℂ (fun u => K_base.lift.graph ε i u qi) (y ε) v) := by
    let dJi : ℂ × MPt → P9Pt := fun p => fderiv ℂ (fun u => Ji (p.1, u)) p.2 v
    have hdJiA : AnalyticAt ℂ dJi (0, y 0) := strict_spatial_fderiv_analyticAt hJiA v
    have hdJi_yA : ∀ a : Fin 5, AnalyticAt ℂ (fun ε => dJi (ε, y ε) a) 0 := fun a =>
      AnalyticAt.comp (g := fun p : ℂ × MPt => dJi p a) (f := fun ε => (ε, y ε))
        (AnalyticAt.comp (g := fun w : P9Pt => w a) (f := dJi)
          ((ContinuousLinearMap.proj a : P9Pt →L[ℂ] ℂ).analyticAt _) hdJiA)
        (analyticAt_id.prod (AnalyticAt.pi hyA))
    have hJi_yA : AnalyticAt ℂ (fun ε => Ji (ε, y ε)) 0 :=
      AnalyticAt.comp (g := Ji) (f := fun ε => (ε, y ε)) hJiA
        (analyticAt_id.prod (AnalyticAt.pi hyA))
    -- Chain rule: `k5Alpha (L (ε, y ε)) (dL (ε, y ε)) = ∑ a, dJi(ε, y ε) a * k5Alpha (φ(Ji)) (D_w φ(Ji) e_a)`
    have hchain_ev : (fun ε => k5Alpha (L (ε, y ε)) (dL (ε, y ε))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Fin 5, dJi (ε, y ε) a *
          k5Alpha (φ ε i j (Ji (ε, y ε)))
            (fderiv ℂ (fun w => φ ε i j w) (Ji (ε, y ε)) (Pi.single a 1)) := by
      have hev1 := (analyticAt_id.prod (AnalyticAt.pi hyA)).continuousAt.eventually
        hJiA.eventually_analyticAt
      have hev2 := (analyticAt_id.prod hJi_yA).continuousAt.eventually
        (hJi0.symm ▸ hφA).eventually_analyticAt
      filter_upwards [hev1, hev2] with ε h1ε h2ε
      have hJiD : DifferentiableAt ℂ (fun u => Ji (ε, u)) (y ε) :=
        (h1ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hφD : DifferentiableAt ℂ (fun w => φ ε i j w) (Ji (ε, y ε)) :=
        (h2ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hcomp := (hφD.hasFDerivAt.comp (y ε) hJiD.hasFDerivAt).fderiv
      have hdLeq : dL (ε, y ε) = fderiv ℂ (fun w => φ ε i j w) (Ji (ε, y ε)) (dJi (ε, y ε)) :=
        congrArg (fun M => M v) hcomp
      have hdecomp : dJi (ε, y ε) = ∑ a : Fin 5, dJi (ε, y ε) a • (Pi.single a (1 : ℂ) : P9Pt) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdLeq, ← s5s_k5AlphaCLM_apply]
      conv_lhs => rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, s5s_k5AlphaCLM_apply]
    -- Apply M2-2 contact pullback law along `w = Ji (ε, y ε)` for each `a : Fin 5`
    have hpull_a : ∀ a : Fin 5,
        jetTrunc (N + 1) (fun ε => k5Alpha (φ ε i j (Ji (ε, y ε)))
            (fderiv ℂ (fun w => φ ε i j w) (Ji (ε, y ε)) (Pi.single a 1))) =
          jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j (Ji (ε, y ε)) *
            k5Alpha (Ji (ε, y ε)) (Pi.single a 1)) := by
      intro a
      let Fa : ℂ × P9Pt → ℂ := fun p =>
        k5Alpha (φ p.1 i j p.2) (fderiv ℂ (fun w => φ p.1 i j w) p.2 (Pi.single a 1)) -
          strictContactMultiplier next p.1 i j p.2 * k5Alpha p.2 (Pi.single a 1)
      have h1A : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
          k5Alpha (φ p.1 i j p.2) (fderiv ℂ (fun w => φ p.1 i j w) p.2 (Pi.single a 1))) (0, z) :=
        strict_k5Alpha_spatial_fderiv_analyticAt hφA (Pi.single a 1)
      have h2A : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
          strictContactMultiplier next p.1 i j p.2 * k5Alpha p.2 (Pi.single a 1)) (0, z) := by
        have hka : AnalyticAt ℂ (fun p : ℂ × P9Pt => k5Alpha p.2 (Pi.single a 1)) (0, z) := by
          unfold k5Alpha
          refine (analyticAt_const.fun_add ?_).fun_add ?_
          · exact (AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := Prod.snd)
              ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd).fun_mul
              analyticAt_const
          · exact (AnalyticAt.comp (g := fun w : P9Pt => w 3) (f := Prod.snd)
              ((ContinuousLinearMap.proj (3 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd).fun_mul
              analyticAt_const
        exact (strictContactMultiplier_analyticAt next hGraph.1 i j hz).fun_mul hka
      have hFa0 : ∀ᶠ w in 𝓝 z, jetTrunc (N + 1) (fun ε => Fa (ε, w)) = 0 := by
        filter_upwards [(hGraph.1.2.1 i j).1.mem_nhds hz,
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun w : P9Pt => ((0 : ℂ), w)) z).eventually
            h1A.eventually_analyticAt,
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun w : P9Pt => ((0 : ℂ), w)) z).eventually
            h2A.eventually_analyticAt] with w hw h1w h2w
        rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (s5s_slice_eps h1w) (s5s_slice_eps h2w)]
        exact sub_eq_zero.2 (strictContactMultiplier_pullback_law next hP hGraph.1 hGraph.2.1
          (fun a' b' m _ y' hy' => k5CubicGauge_analyticAt (hCG a' b' (m + 1)) hy')
          (fun a' b' w' hw' => ⟨hres_pt.1 a' b' w' hw', hres_pt.2 a' b' w' hw'⟩) i j hw (Pi.single a 1))
      have h0 := hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) Fa (fun ε => Ji (ε, y ε))
        (hJi0.symm ▸ h1A.fun_sub h2A)
        (fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := fun ε => Ji (ε, y ε))
          ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hJi_yA)
        (hJi0.symm ▸ hFa0)
      have h1_y : AnalyticAt ℂ (fun ε =>
          k5Alpha (φ ε i j (Ji (ε, y ε))) (fderiv ℂ (fun w => φ ε i j w) (Ji (ε, y ε)) (Pi.single a 1))) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × P9Pt =>
            k5Alpha (φ p.1 i j p.2) (fderiv ℂ (fun w => φ p.1 i j w) p.2 (Pi.single a 1)))
          (f := fun ε => (ε, Ji (ε, y ε))) (hJi0.symm ▸ h1A) (analyticAt_id.prod hJi_yA)
      have h2_y : AnalyticAt ℂ (fun ε =>
          strictContactMultiplier next ε i j (Ji (ε, y ε)) * k5Alpha (Ji (ε, y ε)) (Pi.single a 1)) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × P9Pt =>
            strictContactMultiplier next p.1 i j p.2 * k5Alpha p.2 (Pi.single a 1))
          (f := fun ε => (ε, Ji (ε, y ε))) (hJi0.symm ▸ h2A) (analyticAt_id.prod hJi_yA)
      dsimp only [Fa] at h0
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) h1_y h2_y] at h0
      exact sub_eq_zero.1 h0
    -- Recombine sum over `a : Fin 5` and apply `C_6_3_to5_k5_alpha_fderiv_jet1_comp` to `Ji`
    have hc_JiA : AnalyticAt ℂ (fun ε => strictContactMultiplier next ε i j (Ji (ε, y ε))) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × P9Pt => strictContactMultiplier next p.1 i j p.2)
        (f := fun ε => (ε, Ji (ε, y ε)))
        (hJi0.symm ▸ strictContactMultiplier_analyticAt next hGraph.1 i j hz)
        (analyticAt_id.prod hJi_yA)
    have hka_JiA : ∀ a : Fin 5, AnalyticAt ℂ (fun ε => k5Alpha (Ji (ε, y ε)) (Pi.single a 1)) 0 :=
      fun a => by
        have hJic := fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := fun ε => Ji (ε, y ε))
          ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hJi_yA
        unfold k5Alpha
        exact (analyticAt_const.fun_add ((hJic 2).fun_mul analyticAt_const)).fun_add
          ((hJic 3).fun_mul analyticAt_const)
    have hterm1A : ∀ a : Fin 5, AnalyticAt ℂ (fun ε => k5Alpha (φ ε i j (Ji (ε, y ε)))
        (fderiv ℂ (fun w => φ ε i j w) (Ji (ε, y ε)) (Pi.single a 1))) 0 := fun a =>
      AnalyticAt.comp (g := fun p : ℂ × P9Pt =>
          k5Alpha (φ p.1 i j p.2) (fderiv ℂ (fun w => φ p.1 i j w) p.2 (Pi.single a 1)))
        (f := fun ε => (ε, Ji (ε, y ε)))
        (hJi0.symm ▸ strict_k5Alpha_spatial_fderiv_analyticAt hφA (Pi.single a 1))
        (analyticAt_id.prod hJi_yA)
    have hstep1 : jetTrunc (N + 1) (fun ε => k5Alpha (L (ε, y ε)) (dL (ε, y ε))) =
        jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j (Ji (ε, y ε)) *
          k5Alpha (Ji (ε, y ε)) (dJi (ε, y ε))) := by
      have hsum_ka : ∀ ε, k5Alpha (Ji (ε, y ε)) (dJi (ε, y ε)) =
          ∑ a : Fin 5, dJi (ε, y ε) a * k5Alpha (Ji (ε, y ε)) (Pi.single a 1) := fun ε => by
        rw [← s5s_k5AlphaCLM_apply]
        have hdecomp : dJi (ε, y ε) = ∑ a : Fin 5, dJi (ε, y ε) a • (Pi.single a (1 : ℂ) : P9Pt) := by
          funext b; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul, s5s_k5AlphaCLM_apply]
      have hαJiA : AnalyticAt ℂ (fun ε => k5Alpha (Ji (ε, y ε)) (dJi (ε, y ε))) 0 := by
        rw [show (fun ε => k5Alpha (Ji (ε, y ε)) (dJi (ε, y ε))) =
          fun ε => ∑ a : Fin 5, dJi (ε, y ε) a * k5Alpha (Ji (ε, y ε)) (Pi.single a 1) from funext hsum_ka]
        exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdJi_yA a).fun_mul (hka_JiA a)
      rw [hJC.1.2.1 (N + 1) hchain_ev,
        hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ => (hdJi_yA a).fun_mul (hterm1A a)),
        hJC.1.2.2.2.2.2.2.1 (N + 1) hc_JiA hαJiA,
        show (fun ε => k5Alpha (Ji (ε, y ε)) (dJi (ε, y ε))) =
          fun ε => ∑ a : Fin 5, dJi (ε, y ε) a * k5Alpha (Ji (ε, y ε)) (Pi.single a 1) from funext hsum_ka,
        hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ => (hdJi_yA a).fun_mul (hka_JiA a)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hdJi_yA a) (hterm1A a), hpull_a a,
        hJC.1.2.2.2.2.2.2.1 (N + 1) hc_JiA (hka_JiA a),
        hJC.1.2.2.2.2.2.2.1 (N + 1) (hdJi_yA a) (hka_JiA a)]
      ring
    have hc_eq : jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j (Ji (ε, y ε))) =
        jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j z) :=
      C_6_jet_multivariate_comp_inner (Fin 5) (N + 1)
        (fun p => strictContactMultiplier next p.1 i j p.2) (fun ε => Ji (ε, y ε)) (fun _ => z)
        hJi_yA analyticAt_const
        (hJi0.symm ▸ strictContactMultiplier_analyticAt next hGraph.1 i j hz)
        (funext hJi_y)
    have hαJi_ev : (fun ε => k5Alpha (Ji (ε, y ε)) (dJi (ε, y ε))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => fderiv ℂ (fun u => K_base.lift.graph ε i u qi) (y ε) v := by
      have hmap3 : AnalyticAt ℂ (fun ε => (ε, y ε, qi)) 0 :=
        analyticAt_id.prod ((AnalyticAt.pi hyA).prod analyticAt_const)
      filter_upwards [hmap3.continuousAt.eventually hGi3.eventually_analyticAt] with ε hGε
      have hfA : AnalyticAt ℂ (fun p : MPt × K5Dir => K_base.lift.graph ε i p.1 p.2) (y ε, qi) :=
        AnalyticAt.comp (g := fun p : ℂ × MPt × K5Dir => K_base.lift.graph p.1 i p.2.1 p.2.2)
          (f := fun p : MPt × K5Dir => (ε, p)) hGε (analyticAt_const.prod analyticAt_id)
      have hK3 := C_6_3_to5_k5_alpha_fderiv_jet1_comp hfA (differentiableAt_const qi) v
      rw [s5s_k5AlphaCLM_apply] at hK3
      exact hK3
    have hc_zA : AnalyticAt ℂ (fun ε => strictContactMultiplier next ε i j z) 0 :=
      s5s_slice_eps (strictContactMultiplier_analyticAt next hGraph.1 i j hz)
    have hgi_yA : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => K_base.lift.graph ε i u qi) (y ε) v) 0 :=
      AnalyticAt.comp
        (g := fun p : ℂ × MPt × K5Dir => fderiv ℂ (fun u => K_base.lift.graph p.1 i u p.2.2) p.2.1 v)
        (f := fun ε => (ε, y ε, qi)) (s5s_graph_spatial_deriv_analyticAt hGi3 v)
        (analyticAt_id.prod ((AnalyticAt.pi hyA).prod analyticAt_const))
    rw [hstep1,
      hJC.1.2.2.2.2.2.2.1 (N + 1) hc_JiA (hgi_yA.congr hαJi_ev.symm),
      hc_eq, hJC.1.2.1 (N + 1) hαJi_ev,
      ← hJC.1.2.2.2.2.2.2.1 (N + 1) hc_zA hgi_yA]
  exact hRHS_eq.symm.trans (hαLR_y.symm.trans hLHS_eq)

/-- Overlap ray velocity scaling: at the landing point of chart `i` onto chart `j`, the tangent
velocities of the auxiliary-metric source rays satisfy
`deriv (rayPoint ε j (φ ε i j z)) 0 ≡ strictContactMultiplier next ε i j z • deriv (rayPoint ε i z) (hitTime ε i j z) (mod ε^(N+2))`. -/
private theorem strict_overlap_ray_velocity_scaling [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_6_3_to5_k5_alpha_fderiv_jet1_comp] [ContactMultHyp T_6_jet_multivariate_comp_inner] [ContactMultHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ next.overlap i j) (a : Index) :
    jetTrunc (N + 1) (fun ε =>
        deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) =
      jetTrunc (N + 1) (fun ε =>
        strictContactMultiplier next ε i j z *
          deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  let φ := ft4PolyTransition next.point
  let τ : ℂ → ℂ := fun ε => K_base.lift.hitTime ε i j z
  let x_i : ℂ → ℂ → MPt := fun ε t => K_base.lift.rayPoint ε i z t
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
  let y : ℂ → MPt := fun ε => x_j ε 0
  let v_i : ℂ → MPt := fun ε => deriv (x_i ε) (τ ε)
  let v_j : ℂ → MPt := fun ε => deriv (x_j ε) 0
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀_n := hfit.1
  have hrdir : 1 < r_dir_n := hGraph.2.2.2.1
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hrdir hGraph.2.2.2.2.2.1
  have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
  have hφ0 : φ 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
  have hw_ch : k5Transition i j z ∈ next.chart j := by
    have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
      rw [← hφ0]; funext m; exact (hJC.1.1 (N + 1) _).symm
    exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
  have hw_base : φ 0 i j z ∈ readoutRayBase { next with density := den_pre } K_base j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
  have hy0_in : y 0 ∈ ball (0 : MPt) r_pt_n := by
    change K_base.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n
    rw [hφ0]
    exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_pre } d_pre ft14LightConstBundle K_base
      hGraph hCan hw_ch (mem_ball_self hρ₀)).2
  have hτ0_in : τ 0 ∈ ball (0 : ℂ) ρ₀_n := by
    show K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n
    rw [hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz, mem_ball_zero_iff]
    exact hfit.2.2 i j z hz
  have hqi_norm : ‖(![z 2, z 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 i z hz_ch).1; exact (hfit.2.1 i z hz_ch).2.1]
  have hqj_norm : ‖(![(k5Transition i j z) 2, (k5Transition i j z) 4] : K5Dir)‖ < r_dir_n :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
      fin_cases s <;> [exact (hfit.2.1 j _ hw_ch).1; exact (hfit.2.1 j _ hw_ch).2.1]
  -- Analyticities
  have hφA : AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 i j p.2) (0, z) :=
    (C_5_moser_local_moving_contact_v1.1 next hGraph.1).1 i j 0 z hz
  have hφ_eps : AnalyticAt ℂ (fun ε => φ ε i j z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 i j p.2) (f := fun ε : ℂ => (ε, z))
      hφA (analyticAt_id.prod analyticAt_const)
  have hτA : AnalyticAt ℂ τ 0 := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀_n, ∀ b : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => x_i p.1 p.2 b) (0, t) := fun t ht b =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).1 b
  have hR3j : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × P9Pt × ℂ =>
      K_base.lift.rayPoint p.1 j p.2.1 p.2.2 b) (0, φ 0 i j z, 0) := fun b =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 b
  have hxj_A : ∀ b : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => x_j p.1 p.2 b) (0, 0) := fun b =>
    AnalyticAt.comp (g := fun p : ℂ × P9Pt × ℂ => K_base.lift.rayPoint p.1 j p.2.1 p.2.2 b)
      (f := fun p : ℂ × ℂ => (p.1, φ p.1 i j z, p.2)) (hR3j b)
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst)
        hφ_eps analyticAt_fst).prod analyticAt_snd))
  have hyA : ∀ b : Index, AnalyticAt ℂ (fun ε => y ε b) 0 := fun b => s5s_slice_eps (hxj_A b)
  have hxiτ_A : ∀ b : Index, AnalyticAt ℂ (fun ε => x_i ε (τ ε) b) 0 := fun b =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 b) (f := fun ε => (ε, τ ε))
      (hxi_A _ hτ0_in b) (analyticAt_id.prod hτA)
  have hland : ∀ b : Index, jetTrunc (N + 1) (fun ε => x_i ε (τ ε) b) =
      jetTrunc (N + 1) (fun ε => y ε b) := by
    intro b
    have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 b
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL
    exact hL
  have hxiτ_0 : x_i 0 (τ 0) = y 0 := funext fun b => by
    have hr := congrArg (residue (N + 1)) (hland b)
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  have hvi_coord : ∀ b : Index, (fun ε => v_i ε b) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun t => x_i ε t b) (τ ε) := fun b => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun t => x_i ε t c) (τ ε) := by
      rw [Filter.eventually_all]; intro c
      exact ((continuousAt_id.prodMk hτA.continuousAt).eventually
        (hxi_A _ hτ0_in c).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 c) (f := fun t => (ε, t)) hε
            (analyticAt_const.prod analyticAt_id)
    exact hev.mono fun ε hε =>
      congrFun (hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv b
  have hvj_coord : ∀ b : Index, (fun ε => v_j ε b) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun s => x_j ε s b) 0 := fun b => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun s => x_j ε s c) 0 := by
      rw [Filter.eventually_all]; intro c
      exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (hxj_A c).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun p : ℂ × ℂ => x_j p.1 p.2 c) (f := fun s => (ε, s)) hε
            (analyticAt_const.prod analyticAt_id)
    exact hev.mono fun ε hε =>
      congrFun (hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv b
  have hvi_A : ∀ b : Index, AnalyticAt ℂ (fun ε => v_i ε b) 0 := fun b =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun t => x_i p.1 t b) p.2)
      (f := fun ε => (ε, τ ε)) (hJC.2.1.2.1 (hxi_A _ hτ0_in b))
      (analyticAt_id.prod hτA)).congr (hvi_coord b).symm
  have hvj_A : ∀ b : Index, AnalyticAt ℂ (fun ε => v_j ε b) 0 := fun b =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s => x_j p.1 s b) p.2)
      (f := fun ε => (ε, (0 : ℂ))) (hJC.2.1.2.1 (hxj_A b))
      (analyticAt_id.prod analyticAt_const)).congr (hvj_coord b).symm
  -- Metric & graph analyticities
  have hAux_A : ∀ p q : Index, AnalyticAt ℂ (fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 p q)
      (0, y 0) := fun p q =>
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (y 0) (by rw [hCan.1]; exact hy0_in) p q
  have hAux_yA : ∀ p q : Index, AnalyticAt ℂ (fun ε => K_base.lift.auxMetric ε (y ε) p q) 0 :=
    fun p q => AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 p q)
      (f := fun ε => (ε, y ε)) (hAux_A p q) (analyticAt_id.prod (AnalyticAt.pi hyA))
  have hAux_det : (K_base.lift.auxMetric 0 (y 0)).det ≠ 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 (y 0) (by rw [hCan.1]; exact hy0_in)).1
  have hAuxInv_yA : ∀ p q : Index, AnalyticAt ℂ (fun ε => (K_base.lift.auxMetric ε (y ε))⁻¹ p q) 0 :=
    fun p q => AnalyticMatrixInverse.analyticAt_inverse_component
      (fun ε => K_base.lift.auxMetric ε (y ε)) hAux_yA hAux_det p q
  have hGi3 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => K_base.lift.graph p.1 i p.2.1 p.2.2)
      (0, y 0, ![z 2, z 4]) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.1 i (y 0) (by rw [hCan.1]; exact hy0_in) ![z 2, z 4]
      (by rw [hCan.2.1]; exact hqi_norm)
  have hGj3 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => K_base.lift.graph p.1 j p.2.1 p.2.2)
      (0, y 0, ![(φ 0 i j z) 2, (φ 0 i j z) 4]) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.1 j (y 0) (by rw [hCan.1]; exact hy0_in)
      ![(φ 0 i j z) 2, (φ 0 i j z) 4] (by rw [hCan.2.1, hφ0]; exact hqj_norm)
  -- Ray equation at `t = 0` for chart `j` along moving `φ ε i j z`
  have hray_j : ∀ b : Index,
      jetTrunc (N + 1) (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_j ε) (Pi.single b 1)) =
        jetTrunc (N + 1) (fun ε =>
          fderiv ℂ (fun u => K_base.lift.graph ε j u ![(φ ε i j z) 2, (φ ε i j z) 4]) (y ε)
            (Pi.single b 1)) := by
    intro b
    have hchart_j_open : IsOpen (next.chart j) := by
      rw [← (hGraph.1.2.2.1 j).1]; exact (hGraph.1.2.1 j j).1
    let Fj1 : ℂ × P9Pt → ℂ := fun p =>
      ∑ c : Index, deriv (fun s => K_base.lift.rayPoint p.1 j p.2 s c) 0 *
        K_base.lift.auxMetric p.1 (K_base.lift.rayPoint p.1 j p.2 0) c b
    let Fj2 : ℂ × P9Pt → ℂ := fun p =>
      fderiv ℂ (fun u => K_base.lift.graph p.1 j u ![p.2 2, p.2 4])
        (K_base.lift.rayPoint p.1 j p.2 0) (Pi.single b 1)
    have hR0j_A : AnalyticAt ℂ (fun p : ℂ × P9Pt => K_base.lift.rayPoint p.1 j p.2 0) (0, φ 0 i j z) :=
      AnalyticAt.pi fun c =>
        AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => K_base.lift.rayPoint v.1 j v.2.1 v.2.2 c)
          (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ))) (hR3j c)
          (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    have hFj1A : AnalyticAt ℂ Fj1 (0, φ 0 i j z) :=
      Finset.analyticAt_fun_sum Finset.univ fun c _ => by
        have hR3c : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ =>
            K_base.lift.rayPoint p.1.1 j p.1.2 p.2 c) ((0, φ 0 i j z), 0) :=
          AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => K_base.lift.rayPoint v.1 j v.2.1 v.2.2 c)
            (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, p.1.2, p.2)) (hR3j c)
            ((analyticAt_fst.comp analyticAt_fst).prod
              ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
        have hd_c : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
            deriv (fun s => K_base.lift.rayPoint p.1 j p.2 s c) 0) (0, φ 0 i j z) :=
          AnalyticAt.comp
            (g := fun p : (ℂ × P9Pt) × ℂ => deriv (fun s => K_base.lift.rayPoint p.1.1 j p.1.2 s c) p.2)
            (f := fun p : ℂ × P9Pt => (p, (0 : ℂ))) (hJC.2.1.2.1 hR3c)
            (analyticAt_id.prod analyticAt_const)
        have hAcb : AnalyticAt ℂ (fun p : ℂ × P9Pt =>
            K_base.lift.auxMetric p.1 (K_base.lift.rayPoint p.1 j p.2 0) c b) (0, φ 0 i j z) :=
          AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 c b)
            (f := fun p : ℂ × P9Pt => (p.1, K_base.lift.rayPoint p.1 j p.2 0))
            (hAux_A c b) (analyticAt_fst.prod hR0j_A)
        exact hd_c.fun_mul hAcb
    have hFj2A : AnalyticAt ℂ Fj2 (0, φ 0 i j z) := by
      have hqw : AnalyticAt ℂ (fun p : ℂ × P9Pt => (![p.2 2, p.2 4] : K5Dir)) (0, φ 0 i j z) :=
        AnalyticAt.pi fun s => by
          fin_cases s
          · exact AnalyticAt.comp (g := fun w : P9Pt => w 2) (f := Prod.snd)
              ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) analyticAt_snd
          · exact AnalyticAt.comp (g := fun w : P9Pt => w 4) (f := Prod.snd)
              ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) analyticAt_snd
      exact AnalyticAt.comp
        (g := fun p : ℂ × MPt × K5Dir =>
          fderiv ℂ (fun u => K_base.lift.graph p.1 j u p.2.2) p.2.1 (Pi.single b 1))
        (f := fun p : ℂ × P9Pt => (p.1, K_base.lift.rayPoint p.1 j p.2 0, ![p.2 2, p.2 4]))
        (s5s_graph_spatial_deriv_analyticAt hGj3 (Pi.single b 1))
        (analyticAt_fst.prod (hR0j_A.prod hqw))
    have h0_nhds : ∀ᶠ w in 𝓝 (φ 0 i j z), jetTrunc (N + 1) (fun ε => Fj1 (ε, w) - Fj2 (ε, w)) = 0 := by
      have hev1 : ∀ᶠ w in 𝓝 (φ 0 i j z), w ∈ next.chart j := hchart_j_open.mem_nhds (hφ0.symm ▸ hw_ch)
      have hev2 := (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun w : P9Pt => ((0 : ℂ), w)) (φ 0 i j z)).eventually
        hFj1A.eventually_analyticAt
      have hev3 := (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun w : P9Pt => ((0 : ℂ), w)) (φ 0 i j z)).eventually
        hFj2A.eventually_analyticAt
      have hevR : ∀ᶠ w in 𝓝 (φ 0 i j z), ∀ c : Index,
          AnalyticAt ℂ (fun p : ℂ × ℂ => K_base.lift.rayPoint p.1 j w p.2 c) (0, 0) := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const) :
            ContinuousAt (fun w : P9Pt => ((0 : ℂ), w, (0 : ℂ))) (φ 0 i j z)).eventually
            (hR3j c).eventually_analyticAt).mono fun w hw =>
          AnalyticAt.comp (g := fun p : ℂ × P9Pt × ℂ => K_base.lift.rayPoint p.1 j p.2.1 p.2.2 c)
            (f := fun p : ℂ × ℂ => (p.1, w, p.2)) hw
            (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
      filter_upwards [hev1, hev2, hev3, hevR] with w hw_ch' h1w h2w hRw
      have hw_ov : w ∈ next.overlap j j := by rw [(hGraph.1.2.2.1 j).1]; exact hw_ch'
      have hray := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 j j w hw_ov).2.2.2.1 0
        (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀) (Pi.single b 1)
      rw [hCan.2.2.2.2.2.2.2.2.1] at hray
      have hmp_ev : (fun ε => Fj1 (ε, w)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => metricPair (K_base.lift.auxMetric ε (K_base.lift.rayPoint ε j w 0))
            (deriv (K_base.lift.rayPoint ε j w) 0) (Pi.single b 1) := by
        have hevε : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index,
            AnalyticAt ℂ (fun s => K_base.lift.rayPoint ε j w s c) 0 := by
          rw [Filter.eventually_all]; intro c
          exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
            (hRw c).eventually_analyticAt).mono fun ε hε =>
              AnalyticAt.comp (g := fun p : ℂ × ℂ => K_base.lift.rayPoint p.1 j w p.2 c)
                (f := fun s => (ε, s)) hε (analyticAt_const.prod analyticAt_id)
        exact hevε.mono fun ε hε => by
          have hpi : ∀ c, deriv (K_base.lift.rayPoint ε j w) 0 c =
              deriv (fun s => K_base.lift.rayPoint ε j w s c) 0 := fun c =>
            congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv c
          simp only [Fj1, metricPair, dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hpi c, Finset.sum_eq_single b]
          · simp
          · intro e _ heb; simp [Pi.single_eq_of_ne heb]
          · intro hm; exact absurd (Finset.mem_univ b) hm
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (s5s_slice_eps h1w) (s5s_slice_eps h2w),
        hJC.1.2.1 (N + 1) hmp_ev, hray, sub_self]
    have h0 := hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) (fun p => Fj1 p - Fj2 p) (fun ε => φ ε i j z)
      (hFj1A.fun_sub hFj2A)
      (fun m => AnalyticAt.comp (g := fun w : P9Pt => w m) (f := fun ε => φ ε i j z)
        ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_eps)
      h0_nhds
    have h1_φ : AnalyticAt ℂ (fun ε => Fj1 (ε, φ ε i j z)) 0 :=
      AnalyticAt.comp (g := Fj1) (f := fun ε => (ε, φ ε i j z)) hFj1A (analyticAt_id.prod hφ_eps)
    have h2_φ : AnalyticAt ℂ (fun ε => Fj2 (ε, φ ε i j z)) 0 :=
      AnalyticAt.comp (g := Fj2) (f := fun ε => (ε, φ ε i j z)) hFj2A (analyticAt_id.prod hφ_eps)
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) h1_φ h2_φ] at h0
    have hmp_j : (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_j ε) (Pi.single b 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => Fj1 (ε, φ ε i j z) := by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, v_j ε c = deriv (fun s => x_j ε s c) 0 := by
        rw [Filter.eventually_all]; exact hvj_coord
      exact hev.mono fun ε hε => by
        simp only [Fj1, metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hε c, Finset.sum_eq_single b]
        · simp [y, x_j]
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
    rw [hJC.1.2.1 (N + 1) hmp_j]
    exact sub_eq_zero.1 h0
  -- Ray equation at `t = τ ε` for chart `i`, then transfer `x_i(τ) ↦ y`
  have hray_i : ∀ b : Index,
      jetTrunc (N + 1) (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_i ε) (Pi.single b 1)) =
        jetTrunc (N + 1) (fun ε =>
          fderiv ℂ (fun u => K_base.lift.graph ε i u ![z 2, z 4]) (y ε) (Pi.single b 1)) := by
    intro b
    let Fi1 : ℂ × ℂ → ℂ := fun p =>
      ∑ c : Index, deriv (fun s => x_i p.1 s c) p.2 *
        K_base.lift.auxMetric p.1 (x_i p.1 p.2) c b
    let Fi2 : ℂ × ℂ → ℂ := fun p =>
      fderiv ℂ (fun u => K_base.lift.graph p.1 i u ![z 2, z 4]) (x_i p.1 p.2) (Pi.single b 1)
    have hFi1A : AnalyticAt ℂ Fi1 (0, τ 0) :=
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        (hJC.2.1.2.1 (hxi_A _ hτ0_in c)).fun_mul
          (AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 c b)
            (f := fun p : ℂ × ℂ => (p.1, x_i p.1 p.2))
            (hxiτ_0.symm ▸ hAux_A c b)
            (analyticAt_fst.prod (AnalyticAt.pi (hxi_A _ hτ0_in))))
    have hFi2A : AnalyticAt ℂ Fi2 (0, τ 0) :=
      AnalyticAt.comp
        (g := fun p : ℂ × MPt × K5Dir =>
          fderiv ℂ (fun u => K_base.lift.graph p.1 i u p.2.2) p.2.1 (Pi.single b 1))
        (f := fun p : ℂ × ℂ => (p.1, x_i p.1 p.2, ![z 2, z 4]))
        (hxiτ_0.symm ▸ s5s_graph_spatial_deriv_analyticAt hGi3 (Pi.single b 1))
        (analyticAt_fst.prod ((AnalyticAt.pi (hxi_A _ hτ0_in)).prod analyticAt_const))
    have h0_nhds : ∀ᶠ t in 𝓝 (τ 0), jetTrunc (N + 1) (fun ε => Fi1 (ε, t) - Fi2 (ε, t)) = 0 := by
      have hev1 : ∀ᶠ t in 𝓝 (τ 0), t ∈ ball (0 : ℂ) ρ₀_n := isOpen_ball.mem_nhds hτ0_in
      have hev2 := (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually
        hFi1A.eventually_analyticAt
      have hev3 := (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually
        hFi2A.eventually_analyticAt
      filter_upwards [hev1, hev2, hev3] with t ht h1t h2t
      have hray := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.1 t
        (by rw [hCan.2.2.1]; exact ht) (Pi.single b 1)
      rw [hCan.2.2.2.2.2.2.2.2.1] at hray
      have hmp_ev : (fun ε => Fi1 (ε, t)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => metricPair (K_base.lift.auxMetric ε (x_i ε t)) (deriv (x_i ε) t) (Pi.single b 1) := by
        have hevε : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun s => x_i ε s c) t := by
          rw [Filter.eventually_all]; intro c
          exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
            (hxi_A t ht c).eventually_analyticAt).mono fun ε hε =>
              AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 c) (f := fun s => (ε, s)) hε
                (analyticAt_const.prod analyticAt_id)
        exact hevε.mono fun ε hε => by
          have hpi : ∀ c, deriv (x_i ε) t c = deriv (fun s => x_i ε s c) t := fun c =>
            congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv c
          simp only [Fi1, metricPair, dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hpi c, Finset.sum_eq_single b]
          · simp
          · intro e _ heb; simp [Pi.single_eq_of_ne heb]
          · intro hm; exact absurd (Finset.mem_univ b) hm
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (s5s_slice_eps h1t) (s5s_slice_eps h2t),
        hJC.1.2.1 (N + 1) hmp_ev, hray, sub_self]
    have h0 := hJC.2.1.2.2.2.2.2.2.2.2.1 (N + 1) (fun p => Fi1 p - Fi2 p) τ
      (hFi1A.fun_sub hFi2A) hτA h0_nhds
    have h1_τ : AnalyticAt ℂ (fun ε => Fi1 (ε, τ ε)) 0 :=
      AnalyticAt.comp (g := Fi1) (f := fun ε => (ε, τ ε)) hFi1A (analyticAt_id.prod hτA)
    have h2_τ : AnalyticAt ℂ (fun ε => Fi2 (ε, τ ε)) 0 :=
      AnalyticAt.comp (g := Fi2) (f := fun ε => (ε, τ ε)) hFi2A (analyticAt_id.prod hτA)
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) h1_τ h2_τ] at h0
    have hstep_xiτ : jetTrunc (N + 1) (fun ε => Fi1 (ε, τ ε)) =
        jetTrunc (N + 1) (fun ε => Fi2 (ε, τ ε)) := sub_eq_zero.1 h0
    have hFi1_eq : jetTrunc (N + 1) (fun ε => Fi1 (ε, τ ε)) =
        jetTrunc (N + 1) (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_i ε) (Pi.single b 1)) := by
      have hev : (fun ε => Fi1 (ε, τ ε)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ c : Index, v_i ε c * K_base.lift.auxMetric ε (x_i ε (τ ε)) c b := by
        have hvc : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, v_i ε c = deriv (fun s => x_i ε s c) (τ ε) := by
          rw [Filter.eventually_all]; exact hvi_coord
        exact hvc.mono fun ε hε => Finset.sum_congr rfl fun c _ => by rw [hε c]
      have hmp_y : (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_i ε) (Pi.single b 1)) =
          fun ε => ∑ c : Index, v_i ε c * K_base.lift.auxMetric ε (y ε) c b := funext fun ε => by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      have hAx_i : ∀ c : Index, AnalyticAt ℂ (fun ε => K_base.lift.auxMetric ε (x_i ε (τ ε)) c b) 0 :=
        fun c => AnalyticAt.comp (g := fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 c b)
          (f := fun ε => (ε, x_i ε (τ ε))) (hxiτ_0.symm ▸ hAux_A c b)
          (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
      rw [hJC.1.2.1 (N + 1) hev, hmp_y,
        hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun c _ => (hvi_A c).fun_mul (hAx_i c)),
        hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun c _ => (hvi_A c).fun_mul (hAux_yA c b))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hvi_A c) (hAx_i c),
        hJC.1.2.2.2.2.2.2.1 (N + 1) (hvi_A c) (hAux_yA c b),
        C_6_jet_multivariate_comp_inner Index (N + 1)
          (fun u : ℂ × MPt => K_base.lift.auxMetric u.1 u.2 c b)
          (fun ε => x_i ε (τ ε)) y (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hyA)
          (hxiτ_0.symm ▸ hAux_A c b) (funext hland)]
    have hFi2_eq : jetTrunc (N + 1) (fun ε => Fi2 (ε, τ ε)) =
        jetTrunc (N + 1) (fun ε =>
          fderiv ℂ (fun u => K_base.lift.graph ε i u ![z 2, z 4]) (y ε) (Pi.single b 1)) :=
      C_6_jet_multivariate_comp_inner Index (N + 1)
        (fun u : ℂ × MPt => fderiv ℂ (fun w => K_base.lift.graph u.1 i w ![z 2, z 4]) u.2 (Pi.single b 1))
        (fun ε => x_i ε (τ ε)) y (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hyA)
        (hxiτ_0.symm ▸ AnalyticAt.comp
          (g := fun p : ℂ × MPt × K5Dir =>
            fderiv ℂ (fun w => K_base.lift.graph p.1 i w p.2.2) p.2.1 (Pi.single b 1))
          (f := fun u : ℂ × MPt => (u.1, u.2, ![z 2, z 4]))
          (s5s_graph_spatial_deriv_analyticAt hGi3 (Pi.single b 1))
          (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)))
        (funext hland)
    exact hFi1_eq.symm.trans (hstep_xiτ.trans hFi2_eq)
  -- Combine `hray_j`, `s5s_grad_scaling`, `hray_i`, and contract with `(g_aux ε (y ε))⁻¹`
  have hc_eps : AnalyticAt ℂ (fun ε => strictContactMultiplier next ε i j z) 0 :=
    s5s_slice_eps (strictContactMultiplier_analyticAt next hGraph.1 i j hz)
  have hmp_jA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
      metricPair (K_base.lift.auxMetric ε (y ε)) (v_j ε) (Pi.single b 1)) 0 := fun b => by
    have e : (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_j ε) (Pi.single b 1)) =
        fun ε => ∑ c : Index, v_j ε c * K_base.lift.auxMetric ε (y ε) c b := funext fun ε => by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro e _ heb; simp [Pi.single_eq_of_ne heb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hvj_A c).fun_mul (hAux_yA c b)
  have hmp_iA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
      metricPair (K_base.lift.auxMetric ε (y ε)) (v_i ε) (Pi.single b 1)) 0 := fun b => by
    have e : (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_i ε) (Pi.single b 1)) =
        fun ε => ∑ c : Index, v_i ε c * K_base.lift.auxMetric ε (y ε) c b := funext fun ε => by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro e _ heb; simp [Pi.single_eq_of_ne heb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hvi_A c).fun_mul (hAux_yA c b)
  have hgi_yA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
      fderiv ℂ (fun u => K_base.lift.graph ε i u ![z 2, z 4]) (y ε) (Pi.single b 1)) 0 := fun b =>
    AnalyticAt.comp
      (g := fun p : ℂ × MPt × K5Dir =>
        fderiv ℂ (fun u => K_base.lift.graph p.1 i u p.2.2) p.2.1 (Pi.single b 1))
      (f := fun ε => (ε, y ε, ![z 2, z 4]))
      (s5s_graph_spatial_deriv_analyticAt hGi3 (Pi.single b 1))
      (analyticAt_id.prod ((AnalyticAt.pi hyA).prod analyticAt_const))
  have hpair_eq : ∀ b : Index,
      jetTrunc (N + 1) (fun ε => metricPair (K_base.lift.auxMetric ε (y ε)) (v_j ε) (Pi.single b 1)) =
        jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j z *
          metricPair (K_base.lift.auxMetric ε (y ε)) (v_i ε) (Pi.single b 1)) := fun b => by
    rw [hray_j b, s5s_grad_scaling next den_pre d_pre hP hGraph hCG K_base hCan hz (Pi.single b 1),
      hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hgi_yA b), ← hray_i b,
      ← hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hmp_iA b)]
  -- Contract with `(K_base.lift.auxMetric ε (y ε))⁻¹ a b`
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (K_base.lift.auxMetric ε (y ε)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det _ hAux_yA).continuousAt.eventually_ne hAux_det
  have hinv_recover : ∀ (w : ℂ → MPt),
      (fun ε => w ε a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b : Index, (K_base.lift.auxMetric ε (y ε))⁻¹ a b *
          metricPair (K_base.lift.auxMetric ε (y ε)) (w ε) (Pi.single b 1) := fun w =>
    hdet_ev.mono fun ε hε => by
      have hmp : ∀ b : Index, metricPair (K_base.lift.auxMetric ε (y ε)) (w ε) (Pi.single b 1) =
          ∑ c : Index, K_base.lift.auxMetric ε (y ε) b c * w ε c := fun b => by
        simp only [metricPair, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [Pi.single_eq_same, mul_one]
          rw [hCan.2.2.2.2.2.1, hJC.2.2.1 _ ε _ c b, mul_comm]
        · intro e _ heb; simp [Pi.single_eq_of_ne heb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      simp_rw [hmp]
      calc w ε a
          = ∑ c : Index, (if a = c then (1 : ℂ) else 0) * w ε c := by simp
        _ = ∑ c : Index, (∑ b : Index, (K_base.lift.auxMetric ε (y ε))⁻¹ a b *
              K_base.lift.auxMetric ε (y ε) b c) * w ε c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hm : (∑ b : Index, (K_base.lift.auxMetric ε (y ε))⁻¹ a b *
                  K_base.lift.auxMetric ε (y ε) b c) =
                  ((K_base.lift.auxMetric ε (y ε))⁻¹ * K_base.lift.auxMetric ε (y ε)) a c := rfl
              rw [hm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε), Matrix.one_apply]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  change jetTrunc (N + 1) (fun ε => v_j ε a) =
    jetTrunc (N + 1) (fun ε => strictContactMultiplier next ε i j z * v_i ε a)
  rw [hJC.1.2.1 (N + 1) (hinv_recover v_j),
    hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hvi_A a),
    hJC.1.2.1 (N + 1) (hinv_recover v_i),
    hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun b _ => (hAuxInv_yA a b).fun_mul (hmp_jA b)),
    hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun b _ => (hAuxInv_yA a b).fun_mul (hmp_iA b)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hAuxInv_yA a b) (hmp_jA b),
    hpair_eq b, hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hmp_iA b),
    hJC.1.2.2.2.2.2.2.1 (N + 1) (hAuxInv_yA a b) (hmp_iA b)]
  ring

/-- Stage 2 main theorem: rebundling any canonical readout `K_base` (with vanishing trace-free
Schouten `mod ε^(N+2)`) with the true contact pullback multiplier `c_pre := strictContactMultiplier next`
yields BOTH `IsStrictSourceContactMultiplier` (M2-1..3) and vanishing `finiteSourceOpticalDefect`
modulo `ε^(N+2)` on every overlap. -/
private theorem strict_s5_optical_with_contact_multiplier [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_flat_charts_contact] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_5_1_jet_pullback_comp_outer] [ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] [ContactMultHyp T_6_3_to5_k5_alpha_fderiv_jet1_comp] [ContactMultHyp T_5_ft14_step_optical_ode_v1] [ContactMultHyp T_6_jet_multivariate_comp_inner] [ContactMultHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (hDen : FT14LightStageDensityHyp { next with density := den_pre } r_pt_n d_pre)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre ε) x b c) = 0)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base) :
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let c_pre := strictContactMultiplier next
    let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
    let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
    (∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
      c_pre 0 i j z = k5Multiplier i j z) ∧
    IsStrictSourceContactMultiplier before0 K ∧
    ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0 := by
  intro before0 c_pre B_pre K
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hStrict : IsStrictSourceContactMultiplier before0 K :=
    strictContactMultiplier_isStrict_of_graphHyp before0 K hP hGraph hCG
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  refine ⟨hStrict.1, hStrict, ?_⟩
  intro i j z hz q
  let φ := ft4PolyTransition next.point
  let τ : ℂ → ℂ := fun ε => K_base.lift.hitTime ε i j z
  let x_i : ℂ → ℂ → MPt := fun ε t => K_base.lift.rayPoint ε i z t
  let x_j : ℂ → ℂ → MPt := fun ε s => K_base.lift.rayPoint ε j (φ ε i j z) s
  let v_i : ℂ → MPt := fun ε => deriv (x_i ε) (τ ε)
  let v_j : ℂ → MPt := fun ε => deriv (x_j ε) 0
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀_n := hfit.1
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
  have hφ0 : φ 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
  have hw_ch : k5Transition i j z ∈ next.chart j := by
    have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
      rw [← hφ0]; funext m; exact (hJC.1.1 (N + 1) _).symm
    exact (hGraph.1.2.1 j i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i j z hz).1)
  have hw_base : φ 0 i j z ∈ readoutRayBase before0 K_base j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
  have hy0_in : x_j 0 0 ∈ ball (0 : MPt) r_pt_n := by
    change K_base.lift.rayPoint 0 j (φ 0 i j z) 0 ∈ ball (0 : MPt) r_pt_n
    rw [hφ0]
    exact (hJC.2.2.2.2.2.2.2.2.1 before0 d_pre ft14LightConstBundle K_base
      hGraph hCan hw_ch (mem_ball_self hρ₀)).2
  have hτ0_in : τ 0 ∈ ball (0 : ℂ) ρ₀_n := by
    show K_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀_n
    rw [hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz, mem_ball_zero_iff]
    exact hfit.2.2 i j z hz
  have hφ_eps : AnalyticAt ℂ (fun ε => φ ε i j z) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 i j p.2) (f := fun ε : ℂ => (ε, z))
      ((C_5_moser_local_moving_contact_v1.1 next hGraph.1).1 i j 0 z hz)
      (analyticAt_id.prod analyticAt_const)
  have hτA : AnalyticAt ℂ τ 0 := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hxi_A : ∀ t ∈ ball (0 : ℂ) ρ₀_n, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => x_i p.1 p.2 a) (0, t) := fun t ht a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t (by rw [hCan.2.2.1]; exact ht)).1 a
  have hxj_A : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => x_j p.1 p.2 a) (0, 0) := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × P9Pt × ℂ => K_base.lift.rayPoint p.1 j p.2.1 p.2.2 a)
      (f := fun p : ℂ × ℂ => (p.1, φ p.1 i j z, p.2))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => φ ε i j z) (f := Prod.fst)
        hφ_eps analyticAt_fst).prod analyticAt_snd))
  have hxiτ_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_i ε (τ ε) a) 0 := fun a =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 a) (f := fun ε => (ε, τ ε))
      (hxi_A _ hτ0_in a) (analyticAt_id.prod hτA)
  have hxj0_A : ∀ a : Index, AnalyticAt ℂ (fun ε => x_j ε 0 a) 0 := fun a => s5s_slice_eps (hxj_A a)
  have hland : ∀ a : Index, jetTrunc (N + 1) (fun ε => x_i ε (τ ε) a) =
      jetTrunc (N + 1) (fun ε => x_j ε 0 a) := by
    intro a
    have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 a
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL
    exact hL
  have hxiτ_0 : x_i 0 (τ 0) = x_j 0 0 := funext fun a => by
    have hr := congrArg (residue (N + 1)) (hland a)
    rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
  have hvi_coord : ∀ a : Index, (fun ε => v_i ε a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun t => x_i ε t a) (τ ε) := fun a => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun t => x_i ε t c) (τ ε) := by
      rw [Filter.eventually_all]; intro c
      exact ((continuousAt_id.prodMk hτA.continuousAt).eventually
        (hxi_A _ hτ0_in c).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun p : ℂ × ℂ => x_i p.1 p.2 c) (f := fun t => (ε, t)) hε
            (analyticAt_const.prod analyticAt_id)
    exact hev.mono fun ε hε =>
      congrFun (hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv a
  have hvj_coord : ∀ a : Index, (fun ε => v_j ε a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun s => x_j ε s a) 0 := fun a => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun s => x_j ε s c) 0 := by
      rw [Filter.eventually_all]; intro c
      exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (hxj_A c).eventually_analyticAt).mono fun ε hε =>
          AnalyticAt.comp (g := fun p : ℂ × ℂ => x_j p.1 p.2 c) (f := fun s => (ε, s)) hε
            (analyticAt_const.prod analyticAt_id)
    exact hev.mono fun ε hε =>
      congrFun (hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv a
  have hvi_A : ∀ a : Index, AnalyticAt ℂ (fun ε => v_i ε a) 0 := fun a =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun t => x_i p.1 t a) p.2)
      (f := fun ε => (ε, τ ε)) (hJC.2.1.2.1 (hxi_A _ hτ0_in a))
      (analyticAt_id.prod hτA)).congr (hvi_coord a).symm
  have hvj_A : ∀ a : Index, AnalyticAt ℂ (fun ε => v_j ε a) 0 := fun a =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s => x_j p.1 s a) p.2)
      (f := fun ε => (ε, (0 : ℂ))) (hJC.2.1.2.1 (hxj_A a))
      (analyticAt_id.prod analyticAt_const)).congr (hvj_coord a).symm
  have hcollinear : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => v_j ε a) =
        jetTrunc (N + 1) (fun ε => c_pre ε i j z * v_i ε a) := fun a =>
    strict_overlap_ray_velocity_scaling next den_pre d_pre hP hGraph hCG K_base hCan hz a
  -- Optical ODE evolution along ray `i` evaluated at `t = τ ε`
  have hEv := C_5_ft14_step_optical_ode_v1.1 before0 d_pre ft14LightConstBundle K_base
    hGraph hDen hCan (fun x hx b c => by rw [hCan.2.2.2.2.2.2.1]; exact hP0 x hx b c) hz_ch
  have hsi_A : ∀ s : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState K_base.lift ε i z s) 0 := fun s => by
    have hσ0 := (hEv 0 (mem_ball_self hρ₀)).1
    fin_cases s
    · exact AnalyticAt.comp (g := fun p : ℂ × ℂ => sourceRayDensity K_base.lift p.1 i z p.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) hσ0 (analyticAt_id.prod analyticAt_const)
    · exact AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun t => sourceRayDensity K_base.lift p.1 i z t) p.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hσ0) (analyticAt_id.prod analyticAt_const)
  have hF_A : ∀ r s : Fin 2, AnalyticAt ℂ (fun p : ℂ × ℂ => K_base.lift.fundamental p.1 i p.2 z r s) (0, τ 0) :=
    fun r s => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) (τ 0)
      (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 r s
  have hF_τ_A : ∀ r s : Fin 2, AnalyticAt ℂ (fun ε => K_base.lift.fundamental ε i (τ ε) z r s) 0 := fun r s =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => K_base.lift.fundamental p.1 i p.2 z r s)
      (f := fun ε => (ε, τ ε)) (hF_A r s) (analyticAt_id.prod hτA)
  have hFv_A : ∀ q' : Fin 2, AnalyticAt ℂ (fun ε =>
      ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) q') 0 :=
    fun q' => Finset.analyticAt_fun_sum Finset.univ fun s _ => (hF_τ_A q' s).fun_mul (hsi_A s)
  have hEv_τ : ∀ q' : Fin 2,
      jetTrunc (N + 1) (fun ε => ((K_base.lift.fundamental ε i (τ ε) z).mulVec
          (finiteSourceState K_base.lift ε i z)) q') =
        jetTrunc (N + 1) (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) q') := by
    intro q'
    have hσ_τ := (hEv (τ 0) hτ0_in).1
    have hLHS_A : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        ((K_base.lift.fundamental p.1 i p.2 z).mulVec (finiteSourceState K_base.lift p.1 i z)) q') (0, τ 0) :=
      Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        (hF_A q' s).fun_mul (AnalyticAt.comp (g := fun ε => finiteSourceState K_base.lift ε i z s)
          (f := Prod.fst) (hsi_A s) analyticAt_fst)
    have hRHS_A : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        opticalCauchyJet (sourceRayDensity K_base.lift p.1 i z) p.2 q') (0, τ 0) := by
      fin_cases q'
      · exact hσ_τ
      · exact hJC.2.1.2.1 hσ_τ
    have h0 := hJC.2.1.2.2.2.2.2.2.2.2.1 (N + 1)
      (fun p : ℂ × ℂ => ((K_base.lift.fundamental p.1 i p.2 z).mulVec (finiteSourceState K_base.lift p.1 i z)) q' -
        opticalCauchyJet (sourceRayDensity K_base.lift p.1 i z) p.2 q') τ
      (hLHS_A.fun_sub hRHS_A) hτA
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht => by
        have hF_t : ∀ r s : Fin 2, AnalyticAt ℂ (fun ε => K_base.lift.fundamental ε i t z r s) 0 := fun r s =>
          s5s_slice_eps ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) t
            (by rw [hCan.2.2.1]; exact ht)).2.2.1 r s)
        have hL_t : AnalyticAt ℂ (fun ε =>
            ((K_base.lift.fundamental ε i t z).mulVec (finiteSourceState K_base.lift ε i z)) q') 0 :=
          Finset.analyticAt_fun_sum Finset.univ fun s _ => (hF_t q' s).fun_mul (hsi_A s)
        have hR_t : AnalyticAt ℂ (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) t q') 0 := by
          have hσt := (hEv t ht).1
          fin_cases q'
          · exact s5s_slice_eps hσt
          · exact s5s_slice_eps (hJC.2.1.2.1 hσt)
        rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hL_t hR_t, (hEv t ht).2.2.2.1 q', sub_self])
    have hR_τ : AnalyticAt ℂ (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) q') 0 :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ =>
          opticalCauchyJet (sourceRayDensity K_base.lift p.1 i z) p.2 q')
        (f := fun ε => (ε, τ ε)) hRHS_A (analyticAt_id.prod hτA)
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (hFv_A q') hR_τ] at h0
    exact sub_eq_zero.1 h0
  -- Cancel `finiteSourceOpticalDefect K.lift ε i j z q` for `q = 0, 1`
  have hd_A : AnalyticAt ℂ (fun p : ℂ × MPt => d_pre p.1 p.2) (0, x_j 0 0) := (hDen _ hy0_in).1
  have hdj_A : AnalyticAt ℂ (fun ε => d_pre ε (x_j ε 0)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε => (ε, x_j ε 0))
      hd_A (analyticAt_id.prod (AnalyticAt.pi hxj0_A))
  have hc_eps : AnalyticAt ℂ (fun ε => c_pre ε i j z) 0 := s5s_slice_eps (hStrict.1 i j z hz).1
  have hdef_rw : ∀ ε : ℂ,
      finiteSourceOpticalDefect K.lift ε i j z q =
        finiteSourceState K_base.lift ε j (φ ε i j z) q -
          (if q = 0 then ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 0
           else c_pre ε i j z * ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 1) := by
    intro ε
    change finiteSourceState K_base.lift ε j (φ ε i j z) q -
      ((!![1, 0; 0, c_pre ε i j z] * K_base.lift.fundamental ε i (τ ε) z).mulVec
        (finiteSourceState K_base.lift ε i z)) q = _
    fin_cases q
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [show (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = _ from funext hdef_rw]
  fin_cases q
  · change jetTrunc (N + 1) (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 0 -
      ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 0) = 0
    have hst0_eq : ∀ ε, finiteSourceState K_base.lift ε j (φ ε i j z) 0 = d_pre ε (x_j ε 0) := fun ε => by
      change K_base.lift.density ε (x_j ε 0) = _; rw [hCan.2.2.2.2.1]
    simp_rw [hst0_eq]
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hdj_A (hFv_A 0), hEv_τ 0]
    have hopt0 : (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) 0) =
        fun ε => d_pre ε (x_i ε (τ ε)) := funext fun ε => by
      change K_base.lift.density ε (x_i ε (τ ε)) = _; rw [hCan.2.2.2.2.1]
    rw [hopt0, C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => d_pre p.1 p.2)
      (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
      (hxiτ_0.symm ▸ hd_A) (funext hland), sub_self]
  · change jetTrunc (N + 1) (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 1 -
      c_pre ε i j z * ((K_base.lift.fundamental ε i (τ ε) z).mulVec (finiteSourceState K_base.lift ε i z)) 1) = 0
    let dpd : ℂ × MPt → Index → ℂ := fun p a => fderiv ℂ (fun u => d_pre p.1 u) p.2 (Pi.single a 1)
    have hdpdA : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => dpd p a) (0, x_j 0 0) := fun a =>
      strict_spatial_fderiv_analyticAt hd_A (Pi.single a 1)
    have hdpd_jA : ∀ a : Index, AnalyticAt ℂ (fun ε => dpd (ε, x_j ε 0) a) 0 := fun a =>
      AnalyticAt.comp (g := fun p => dpd p a) (f := fun ε => (ε, x_j ε 0))
        (hdpdA a) (analyticAt_id.prod (AnalyticAt.pi hxj0_A))
    have hdpd_iA : ∀ a : Index, AnalyticAt ℂ (fun ε => dpd (ε, x_i ε (τ ε)) a) 0 := fun a =>
      AnalyticAt.comp (g := fun p => dpd p a) (f := fun ε => (ε, x_i ε (τ ε)))
        (hxiτ_0.symm ▸ hdpdA a) (analyticAt_id.prod (AnalyticAt.pi hxiτ_A))
    have hst1_ev : (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 1) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, dpd (ε, x_j ε 0) a * v_j ε a := by
      have hev1 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxj_A).eventually_analyticAt
      have hev2 := (continuousAt_id.prodMk (AnalyticAt.pi hxj0_A).continuousAt).eventually
        hd_A.eventually_analyticAt
      filter_upwards [hev1, hev2] with ε h1ε h2ε
      have hx_diff : DifferentiableAt ℂ (x_j ε) 0 :=
        (h1ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hd_diff : DifferentiableAt ℂ (d_pre ε) (x_j ε 0) :=
        (h2ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      change deriv (fun s => K_base.lift.density ε (x_j ε s)) 0 = _
      have hcomp : HasDerivAt (fun s => d_pre ε (x_j ε s))
          (fderiv ℂ (d_pre ε) (x_j ε 0) (deriv (x_j ε) 0)) 0 :=
        hd_diff.hasFDerivAt.comp_hasDerivAt 0 hx_diff.hasDerivAt
      rw [hCan.2.2.2.2.1, hcomp.deriv]
      have hdecomp : v_j ε = ∑ a : Index, v_j ε a • (Pi.single a (1 : ℂ) : MPt) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [show deriv (x_j ε) 0 = v_j ε from rfl, hdecomp, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hopt1_ev : (fun ε => opticalCauchyJet (sourceRayDensity K_base.lift ε i z) (τ ε) 1) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, dpd (ε, x_i ε (τ ε)) a * v_i ε a := by
      have hev1 := (continuousAt_id.prodMk hτA.continuousAt).eventually
        (AnalyticAt.pi (hxi_A _ hτ0_in)).eventually_analyticAt
      have hev2 := (continuousAt_id.prodMk (AnalyticAt.pi hxiτ_A).continuousAt).eventually
        (hxiτ_0.symm ▸ hd_A).eventually_analyticAt
      filter_upwards [hev1, hev2] with ε h1ε h2ε
      have hx_diff : DifferentiableAt ℂ (x_i ε) (τ ε) :=
        (h1ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hd_diff : DifferentiableAt ℂ (d_pre ε) (x_i ε (τ ε)) :=
        (h2ε.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      change deriv (fun s => K_base.lift.density ε (x_i ε s)) (τ ε) = _
      have hcomp : HasDerivAt (fun s => d_pre ε (x_i ε s))
          (fderiv ℂ (d_pre ε) (x_i ε (τ ε)) (deriv (x_i ε) (τ ε))) (τ ε) :=
        hd_diff.hasFDerivAt.comp_hasDerivAt (τ ε) hx_diff.hasDerivAt
      rw [hCan.2.2.2.2.1, hcomp.deriv]
      have hdecomp : v_i ε = ∑ a : Index, v_i ε a • (Pi.single a (1 : ℂ) : MPt) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [show deriv (x_i ε) (τ ε) = v_i ε from rfl, hdecomp, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hst1_A : AnalyticAt ℂ (fun ε => finiteSourceState K_base.lift ε j (φ ε i j z) 1) 0 :=
      (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hdpd_jA a).fun_mul (hvj_A a)).congr hst1_ev.symm
    rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hst1_A (hc_eps.fun_mul (hFv_A 1)),
      hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hFv_A 1), hEv_τ 1,
      hJC.1.2.1 (N + 1) hst1_ev, hJC.1.2.1 (N + 1) hopt1_ev,
      hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ => (hdpd_jA a).fun_mul (hvj_A a)),
      hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ => (hdpd_iA a).fun_mul (hvi_A a)),
      Finset.mul_sum]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun a _ => ?_)
    rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hdpd_jA a) (hvj_A a),
      hJC.1.2.2.2.2.2.2.1 (N + 1) (hdpd_iA a) (hvi_A a),
      hcollinear a, hJC.1.2.2.2.2.2.2.1 (N + 1) hc_eps (hvi_A a)]
    have hdpd_eq := C_6_jet_multivariate_comp_inner Index (N + 1) (fun p => dpd p a)
      (fun ε => x_i ε (τ ε)) (fun ε => x_j ε 0) (AnalyticAt.pi hxiτ_A) (AnalyticAt.pi hxj0_A)
      (hxiτ_0.symm ▸ hdpdA a) (funext hland)
    rw [hdpd_eq]
    ring


private theorem strictContactMultiplier_isStrictV2_of_graphHyp [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_flat_charts_contact] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_5_1_jet_pullback_comp_outer] [ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ} (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hφ : ∀ ε i j z, (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      ft4PolyTransition C.point ε i j z)
    (hc : ∀ ε i j z, (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) =
      strictContactMultiplier C ε i j z) :
    IsStrictSourceContactMultiplierV2 C R := by
  have hres := C_5_ft14_step_jet_calculus_v1.2.2.2.1 C hP hGraph.1 hGraph.2.1
    hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  exact ⟨strictContactMultiplier_isStrict_of_graphHyp C R hP hGraph hCG hφ hc,
    hres.1, fun i j z hz => (hφ 0 i j z).trans (hres.2 i j z hz)⟩

private theorem strict_s5_optical_with_contact_multiplier_v2 [ContactMultHyp T_5_moser_local_moving_contact_v1] [ContactMultHyp T_5_1_point_jet_on_saved_inverse] [ContactMultHyp T_5_flat_charts_contact] [ContactMultHyp T_5_ft14_step_jet_calculus_v1] [ContactMultHyp T_5_1_jet_pullback_comp_outer] [ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ] [ContactMultHyp T_6_3_to5_k5_alpha_fderiv_jet1_comp] [ContactMultHyp T_5_ft14_step_optical_ode_v1] [ContactMultHyp T_6_jet_multivariate_comp_inner] [ContactMultHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n)
    (hCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i))
    (hDen : FT14LightStageDensityHyp { next with density := den_pre } r_pt_n d_pre)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre ε) x b c) = 0)
    (K_base : SourceStageReadout)
    (hCan : FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base) :
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let c_pre := strictContactMultiplier next
    let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
    let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
    (∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
      c_pre 0 i j z = k5Multiplier i j z) ∧
    IsStrictSourceContactMultiplierV2 before0 K ∧
    ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0 := by
  intro before0 c_pre B_pre K
  obtain ⟨h1, h2, h3⟩ := strict_s5_optical_with_contact_multiplier next den_pre d_pre
    hP hGraph hCG hDen hP0 K_base hCan
  have hres := C_5_ft14_step_jet_calculus_v1.2.2.2.1 next hP hGraph.1 hGraph.2.1
    hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  exact ⟨h1, ⟨h2, hres.1, hres.2⟩, h3⟩


@[expose] public section

theorem S_5_7_strict_contact_multiplier_v1_v1
    (h_1 : T_5_moser_local_moving_contact_v1)
    (h_2 : T_5_1_point_jet_on_saved_inverse)
    (h_3 : T_5_flat_charts_contact)
    (h_4 : T_5_ft14_step_jet_calculus_v1)
    (h_5 : T_5_1_jet_pullback_comp_outer)
    (h_6 : T_5_1_jet_pullback_eq_of_point_germ)
    (h_7 : T_6_3_to5_k5_alpha_fderiv_jet1_comp)
    (h_8 : T_5_ft14_step_optical_ode_v1)
    (h_9 : T_6_jet_multivariate_comp_inner)
    (h_10 : T_6_jet_trunc_residue) :
    T_5_7_strict_contact_multiplier_v1 := by
  have : ContactMultHyp T_5_moser_local_moving_contact_v1 := ⟨h_1⟩
  have : ContactMultHyp T_5_1_point_jet_on_saved_inverse := ⟨h_2⟩
  have : ContactMultHyp T_5_flat_charts_contact := ⟨h_3⟩
  have : ContactMultHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_4⟩
  have : ContactMultHyp T_5_1_jet_pullback_comp_outer := ⟨h_5⟩
  have : ContactMultHyp T_5_1_jet_pullback_eq_of_point_germ := ⟨h_6⟩
  have : ContactMultHyp T_6_3_to5_k5_alpha_fderiv_jet1_comp := ⟨h_7⟩
  have : ContactMultHyp T_5_ft14_step_optical_ode_v1 := ⟨h_8⟩
  have : ContactMultHyp T_6_jet_multivariate_comp_inner := ⟨h_9⟩
  have : ContactMultHyp T_6_jet_trunc_residue := ⟨h_10⟩
  exact ⟨strictContactMultiplier_analyticAt,
    strictContactMultiplier_zero_eq,
    strictContactMultiplier_isStrictV2_of_graphHyp,
    strict_overlap_ray_velocity_scaling,
    strict_s5_optical_with_contact_multiplier_v2⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
