module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_finite_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_and_finite_comp_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Linarith

/-!
# Proof of Theorem F.6 & Proposition F.7 (`S_f_6_analytic_descent_and_finite_comp_v1_v1`)

Stage-1 assembly of `T_f_6_analytic_descent_and_finite_comp_v1` from `T_f_6_analytic_descent_v1`
(Theorem F.6, Clauses 1–2) and `T_f_7_finite_comparison_v1` (Proposition F.7, Clauses 3–5),
plus the direct zero-adapter wiring proof of Clause (6).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem s67ZAnalytic_restrict {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hsub : U' ⊆ U) :
    f1ZIsAnalytic m U' P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hU'o, hU'c,
   fun r => ⟨fun q hq => (hP.2.2.2.1 r).1 q (hsub hq), fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKU' => hP.2.2.2.2 K hK (hKU'.trans hsub)⟩

private theorem s67Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun _ K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem s67Family_slice_fst {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {D : Set ℂ} {Ω : Set E} {U : Set F1PhasePt} {F : ℂ → E → F1ZSym}
    (hD : IsOpen D) (hF : f4FamilyIsAnalytic m (D ×ˢ Ω) U (fun x : ℂ × E => F x.1 x.2))
    {μ : E} (hμ : μ ∈ Ω) :
    f4FamilyIsAnalytic m D U (fun a => F a μ) := by
  refine ⟨⟨hD, hF.1.2.1, hF.1.2.2.1,
    fun a ha d hd q hq => hF.1.2.2.2.1 (a, μ) ⟨ha, hμ⟩ d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 ((x.1, μ), x.2) ⟨⟨hx.1, hμ⟩, hx.2⟩).comp
        (f := fun y : ℂ × F1PhasePt => ((y.1, μ), y.2))
        (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x |>.prod analyticAt_const).prod
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)),
      fun a ha => (hF.1.2.2.2.2 r).2 (a, μ) ⟨ha, hμ⟩⟩⟩,
    fun S K hS hSD hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 (S ×ˢ ({μ} : Set E)) K (hS.prod isCompact_singleton)
    (Set.prod_mono hSD (Set.singleton_subset_iff.mpr hμ)) hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun a ha => hG.2.2 (a, μ) ⟨ha, rfl⟩⟩

private theorem s67LocalOpMap_mono_tgt {V W W' : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap V W φ0 E0) (hW'o : IsOpen W') (hW'c : f1IsConic W') (hsub : W' ⊆ W) :
    f1IsLocalOpMap V W' φ0 E0 :=
  ⟨fun P Q hPQ d q hq => h.1 P Q hPQ d q (hsub hq),
   fun d q hq => h.2.1 d q (hsub hq),
   fun P Q d q hq => h.2.2.1 P Q d q (hsub hq),
   fun c P d q hq => h.2.2.2.1 c P d q (hsub hq),
   fun m P hP => ⟨s67ZAnalytic_restrict (h.2.2.2.2.1 m P hP).1 hW'o hW'c hsub,
     fun q hq => (h.2.2.2.2.1 m P hP).2 q (hsub hq)⟩,
   fun m n P Q hP hQ d q hq => h.2.2.2.2.2.1 m n P Q hP hQ d q (hsub hq),
   fun m P hP d q hq => h.2.2.2.2.2.2 m P hP d q (hsub hq)⟩

private theorem s67LocalOpMap_mono_src {V V' W : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap V W φ0 E0) (hVo : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ V') :
    f1IsLocalOpMap V' W φ0 E0 :=
  ⟨fun P Q hPQ => h.1 P Q (fun d q hq => hPQ d q (hsub hq)),
   h.2.1, h.2.2.1, h.2.2.2.1,
   fun m P hP => h.2.2.2.2.1 m P (s67ZAnalytic_restrict hP hVo hVc hsub),
   fun m n P Q hP hQ => h.2.2.2.2.2.1 m n P Q
     (s67ZAnalytic_restrict hP hVo hVc hsub) (s67ZAnalytic_restrict hQ hVo hVc hsub),
   fun m P hP => h.2.2.2.2.2.2 m P (s67ZAnalytic_restrict hP hVo hVc hsub)⟩

private theorem s67EdgeCompat_ref_localOpMap {ι E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {isFwd : ι → ι → Bool}
    {U : ι → Set F1PhasePt}
    {O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt}
    {O3_par O3 : ι → ι → ι → Set F1PhasePt} {O4 : ι → ι → ι → ι → Set F1PhasePt}
    {φ0 : ι → ι → F1ZSym → F1ZSym} {E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {H : ι → ι → ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt}
    (hFam : f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ)
    {i j : ι} {V_src W_tgt : Set F1PhasePt} {μ : E} (hμ : μ ∈ Ω_μ)
    (hWo : IsOpen W_tgt) (hWc : f1IsConic W_tgt)
    (hComp : f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j V_src W_tgt) :
    f1IsLocalOpMap V_src W_tgt (φ0 i j) (E0 i j) := by
  have hRa : 0 < R_a := by linarith [hFam.1]
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  have hAntisym := hFam.2.2.1
  have hFlows := hFam.2.2.2.2.2.2.2.2.1
  unfold f4EdgeDomainCompat at hComp
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte] at hComp
    exact hComp.1
  · by_cases hfwd : isFwd i j = true
    · simp only [hij, hfwd, ↓reduceIte] at hComp
      obtain ⟨W_mid, _, _, _, hW_tgt, hLoc, hΦ_mem⟩ := hComp
      obtain ⟨_, hFlow2, _, _⟩ := hFlows i j hfwd
      obtain ⟨_, _, _, _, _, _, _, _, hTgtBig, _, _, _, _, _, _, hΦ0, _⟩ := hFlow2
      have hsub : W_tgt ⊆ W_mid := fun q hq => by
        have h1 := hΦ_mem 0 h0ball μ hμ q hq
        rw [hΦ0 μ hμ q (hTgtBig (hW_tgt hq))] at h1
        exact h1
      exact s67LocalOpMap_mono_tgt hLoc.1 hWo hWc hsub
    · simp only [hij, hfwd, ↓reduceIte] at hComp
      have hfwd_ji : isFwd j i = true := by
        have h1 := hAntisym i j hij; cases h2 : isFwd j i <;> simp [h2, hfwd] at h1 ⊢
      obtain ⟨W_mid, hMo, hMc, hM_tgt, hLoc, hΨ_mem⟩ := hComp
      obtain ⟨_, hFlow2, _, _⟩ := hFlows j i hfwd_ji
      obtain ⟨_, _, _, _, _, _, _, _, hTgtBig, _, _, _, _, hΦΨ, _, hΦ0, _⟩ := hFlow2
      have hsub : W_mid ⊆ V_src := fun q hq => by
        have h1 := (hΨ_mem 0 h0ball μ hμ q hq).1
        have hΨ0 := (hΦΨ 0 h0ball μ hμ q (hM_tgt hq)).2
        rw [hΦ0 μ hμ q (hTgtBig (hM_tgt hq))] at hΨ0
        rwa [hΨ0] at h1
      exact s67LocalOpMap_mono_src hLoc.1 hMo hMc hsub

private theorem s67Edge_const_ode {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R_a : ℝ} {Ω_μ : Set E} {V W : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {φ : ℂ → E → ℤ → F1ZSym → F1ZSym}
    {B : ℂ → E → F1ZSym} {E_cl : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hEdge : f4IsEdgeTransportMap R_a Ω_μ V W φ0 φ B E_cl)
    {μ : E} (hμ : μ ∈ Ω_μ) {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m V P) :
    f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W (fun a => φ a μ m P) ∧
    f1ZEqOn W (φ 0 μ m P) (φ0 P) ∧
    (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
      HasDerivAt (fun τ => φ τ μ m P d q.1 q.2)
        (f1ZComm 1 m (B a μ) (φ a μ m P) d q.1 q.2) a) := by
  have h := hEdge.2.1 m μ (fun _ => P) hμ (s67Family_const Metric.isOpen_ball hP)
  refine ⟨h.1, h.2.1, fun a ha d hdm q hq => ?_⟩
  have hd := h.2.2 a ha d hdm q hq
  have hd0 : (fun e y p => deriv (fun _ : ℂ => P e y p) a) = f1ZZero := by
    ext _ _ _; simp [f1ZZero]
  have hz0 : f1ZEqOn V f1ZZero (f1ZSmul (0 : ℂ) P) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
  have hφ0 : φ a μ m f1ZZero d q.1 q.2 = 0 := by
    rw [(hEdge.2.2 a μ ha hμ).1 m _ _ hz0 d q hq,
      ((hEdge.2.2 a μ ha hμ).2.2.2.1 m 0 P P hP hP).2 d q hq]
    simp [f1ZSmul]
  rwa [hd0, hφ0, add_zero] at hd

/-- Direct zero-adapter wiring of Theorem F.6's analytic descent into Proposition F.7 Clause (4). -/
private theorem s67DirectWiring
    (hF6 : T_f_6_analytic_descent_v1) (hF7 : T_f_7_finite_comparison_v1) :
    ∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (N : ℕ) (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt)
      (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym)
      (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
      (μ : E) (B_old : ι → ι → F1JetSym N),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ →
      μ ∈ Ω_μ →
      let B_fwd : ι → ι → ℂ → E → F1ZSym := fun i j a μ' =>
        f1OfDrop 1 (f1SkewLift (H i j a μ'))
      let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j a μ' =>
        f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ')
          (fun u v τ => Φ u v τ μ') (fun u v τ => Ψ u v τ μ') i j a
      let B_act : ι → ι → ℂ → E → F1ZSym := fun i j a μ' =>
        f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ')
          (fun u v τ => Φ u v τ μ') (fun u v τ => Ψ u v τ μ') i j a
      let R_tr : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ' =>
        f4TripleGen (φ i j a μ' 1) (φ j k a μ' 1) (φ k i a μ' 1)
          (B_act i j a μ') (B_act j k a μ') (B_act i k a μ')
      let C : ι → ι → ι → ℂ → E → F1ZSym := fun i j k a μ' =>
        f4NegUnitZ (fun τ => R_tr i j k τ μ') a
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 1 (O i j) (f1JetCoeff N r (B_old i j))) ∧
        f1JetInIdeal N (O i j) (B_old i j) ∧
        f1JetEqOn N (O i j) (f1JetAdjoint N 1 (B_old i j)) (f1JetNeg N (B_old i j))) →
      (∀ i j (s : Fin 3), ∀ q ∈ O i j,
        let b_ij : ℕ → F1ZSym := fun k d y p =>
          ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_act i j a μ d y p) 0
        let U_ij : F1JetSym N := f4FiniteFundUnit N b_ij
        let Ys : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
        f1JetPrincipal N 0 (f1JetAd N N 0 U_ij (f1JetAdjoint N N U_ij) Ys) q =
          f1JetPrincipal N 0
            (f1JetAd N N 0 (f1JetExp N (B_old i j)) (f1JetExp N (f1JetNeg N (B_old i j))) Ys) q) →
      (∀ i j k,
        f1JetIsNormalizedUnit N (O3 i j k)
          (f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k))) →
      let b_an : ι → ι → ℕ → F1ZSym := fun i j k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_act i j a μ d y p) 0
      let U_an : ι → ι → F1JetSym N := fun i j => f4FiniteFundUnit N (b_an i j)
      let W : ι → ι → F1JetSym N := fun i j => f4FiniteEquivUnit N (U_an i j) (B_old i j)
      let φ_old : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun i j =>
        f1FiniteOverlapMap N (φ0 i j) (B_old i j)
      let C_old : ι → ι → ι → F1JetSym N := fun i j k =>
        f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k)
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (W i j))) ∧
        f1JetIsNormalizedUnit N (O i j) (W i j) ∧
        f1JetIsUnitary N 0 (O i j) (W i j)) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        f1JetEqOn N (O i j) (f4ParamJet N 0 (fun a => φ i j a μ m P))
          (f1JetAd N 0 m (W i j) (f1JetAdjoint N 0 (W i j)) (φ_old i j m P_const))) ∧
      (∀ i j k,
        f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => C i j k a μ))
          (f4FiniteTripleChange N (φ_old i j 0) (W i j) (W j k) (W i k) (C_old i j k))) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        ∀ q ∈ O i j,
          f1JetPrincipal N m (f4ParamJet N 0 (fun a => φ i j a μ m P)) q =
            f1JetPrincipal N m (φ_old i j m P_const) q) ∧
      (∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        let G_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then G else f1ZZero
        ∀ k ≤ N,
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f4ParamJet N 0 (fun a => φ i j a μ 0 G)))
            (f1JetCoeff N k (φ_old i j 0 G_const)) ∧
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f1JetAd N 0 0 (W i j) (f1JetAdjoint N 0 (W i j)) G_const))
            (f1JetCoeff N k G_const)) := by
  intro ι E _ _ _ _ N R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4
    φ0 E0 H Φ Ψ μ B_old hFam hμ B_fwd φ B_act R_tr C hBold hSame hCold_norm
  have hCl1 := hF6.1 ι E R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4
    φ0 E0 H Φ Ψ hFam
  have h1a := hCl1.1
  have hDesc := hCl1.2.2.1.2
  have hAtlas := hFam.2.2.2.2.1
  have hUsec := hFam.2.2.2.2.2.1
  have hOpens := hFam.2.2.2.2.2.2.1
  have hO3par := hFam.2.2.2.2.2.2.2.1
  have hComp_Upar := hFam.2.2.2.2.2.2.2.2.2.1
  have hComp_O3par := hFam.2.2.2.2.2.2.2.2.2.2.2.1
  have hComp_O3_cyc := hFam.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRefCocycle_Opar := hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpar_open : ∀ i j, IsOpen (O_par i j) := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpar_conic : ∀ i j, f1IsConic (O_par i j) := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpar_sub_U : ∀ i j, O_par i j ⊆ U i := fun i j =>
    ((hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      ((hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hOpens i j).2.2.2.2.2.2.2.2.2.2.1)).trans
      (hOpens i j).2.2.1
  have hO_sub_Opar : ∀ i j, O i j ⊆ O_par i j := fun i j => (hOpens i j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hEng_U := hDesc.2.2.2.1
  have hEng_O := hDesc.2.2.2.2.1
  have hEng_O3par := hDesc.2.2.2.2.2.1
  have hEng_O3c := hDesc.2.2.2.2.2.2.1
  have hC_props := hDesc.2.2.2.2.2.2.2.2.2.1
  have hTriple_Opar := hDesc.2.2.2.2.2.2.2.2.2.2.2.1
  exact hF7.2.1 ι N R_a U O_par O O3_par O3 O4 φ0 E0
    (fun i j a => B_act i j a μ) (fun i j a => φ i j a μ) (fun i j k a => C i j k a μ) B_old
    (by linarith [hFam.1]) hAtlas hUsec
    (fun i j => ⟨hOpar_open i j, hOpar_conic i j, hOpar_sub_U i j, hO_sub_Opar i j⟩)
    hO3par
    (fun i j => s67EdgeCompat_ref_localOpMap hFam hμ (hOpar_open i j) (hOpar_conic i j) (hComp_Upar i j))
    (fun i j k => s67EdgeCompat_ref_localOpMap hFam hμ (hO3par i j k).1 (hO3par i j k).2.1 (hComp_O3par i j k))
    (fun i j k => s67EdgeCompat_ref_localOpMap hFam hμ (hAtlas.2.2.1 i j k).1 (hAtlas.2.2.1 i j k).2.1 (hComp_O3_cyc i j k))
    hRefCocycle_Opar
    (fun i j => ⟨s67Family_slice_fst Metric.isOpen_ball (h1a i j).1 hμ,
      fun a ha => (h1a i j).2.1 a ha μ hμ⟩)
    hBold
    (fun i j m P hP =>
      let h := s67Edge_const_ode (hEng_U i j) hμ hP
      ⟨h.1.1, h.2.1, h.2.2⟩)
    (fun i j m P hP =>
      let h := s67Edge_const_ode (hEng_O i j) hμ hP
      ⟨h.1.1, h.2.1, h.2.2⟩)
    (fun i j k m P hP => s67Edge_const_ode (hEng_O3par i j k) hμ hP)
    (fun i j k m Q hQ =>
      let h := (hEng_O3c i j k).2.1 m μ Q hμ hQ
      ⟨h.1.1, h.2.1, h.2.2⟩)
    (fun i j k =>
      ⟨(s67Family_slice_fst Metric.isOpen_ball (hC_props i j k).1 hμ).1,
       (hC_props i j k).2.2 μ hμ,
       fun a ha => (hC_props i j k).2.1 a ha μ hμ,
       fun m P hP a ha => hTriple_Opar i j k m a μ P ha hμ hP⟩)
    hSame hCold_norm

/-- Main assembly theorem: `T_f_6_analytic_descent_and_finite_comp_v1` (Theorem F.6, Prop F.7,
and direct zero-adapter wiring). -/
theorem S_f_6_analytic_descent_and_finite_comp_v1_v1
    (hF6 : T_f_6_analytic_descent_v1) (hF7 : T_f_7_finite_comparison_v1) :
    T_f_6_analytic_descent_and_finite_comp_v1 :=
  ⟨hF6.1, hF6.2, hF7.1, hF7.2.1, hF7.2.2, s67DirectWiring hF6 hF7⟩

end ProjectiveTwistorEinsteinGerms.Cards
