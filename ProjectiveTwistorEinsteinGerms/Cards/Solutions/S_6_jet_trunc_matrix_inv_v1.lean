module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_trunc_matrix_inv_v1.detAnalytic
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}
    (F : E → Matrix (Fin d) (Fin d) ℂ) (p : E)
    (hF : ∀ i j, AnalyticAt ℂ (fun q => F q i j) p) :
    AnalyticAt ℂ (fun q => (F q).det) p := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum Finset.univ
  intro σ _
  exact analyticAt_const.mul
    (Finset.analyticAt_fun_prod Finset.univ fun k _ => hF (σ k) k)

theorem S_6_jet_trunc_matrix_inv_v1.invAnalytic
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}
    (F : E → Matrix (Fin d) (Fin d) ℂ) (p : E)
    (hF : ∀ i j, AnalyticAt ℂ (fun q => F q i j) p)
    (hdet : (F p).det ≠ 0) (i j : Fin d) :
    AnalyticAt ℂ (fun q => (F q)⁻¹ i j) p := by
  have hAdj : AnalyticAt ℂ (fun q => (F q).adjugate i j) p := by
    simp only [Matrix.adjugate_apply]
    apply S_6_jet_trunc_matrix_inv_v1.detAnalytic
    intro a b
    by_cases h : a = j
    · simp only [Matrix.updateRow_apply, h, ite_true]
      exact analyticAt_const
    · simpa only [Matrix.updateRow_apply, h, ite_false] using hF a b
  have hInvDet : AnalyticAt ℂ (fun q => (F q).det⁻¹) p :=
    (S_6_jet_trunc_matrix_inv_v1.detAnalytic F p hF).fun_inv hdet
  simpa only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul] using
    hInvDet.fun_mul hAdj

theorem S_6_jet_trunc_matrix_inv_v1.eventuallyOne
    (hRemainder : T_6_jet_trunc_of_remainder) {N d : ℕ}
    (M : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ᶠ ε in nhds (0 : ℂ), M ε = 1) :
    (show Matrix (Fin d) (Fin d) (JetAlgebra N) from
      fun i j => jetTrunc N (fun ε => M ε i j)) = 1 := by
  apply Matrix.ext
  intro i j
  have hEntry := hRemainder N (fun ε => M ε i j) (fun _ => 0)
    (Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℂ) i j)) analyticAt_const
    (h.mono fun ε hε => by simp only [hε, Polynomial.eval_C, mul_zero, add_zero])
  change jetTrunc N (fun ε => M ε i j) = (1 : Matrix (Fin d) (Fin d) (JetAlgebra N)) i j
  rw [hEntry]
  change algebraMap ℂ (JetAlgebra N) ((1 : Matrix (Fin d) (Fin d) ℂ) i j) = _
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem S_6_jet_trunc_matrix_inv_v1 (hMul : T_6_jet_trunc_matrix_mul)
    (hRemainder : T_6_jet_trunc_of_remainder) (hCoeff : T_6_jet_coeff_trunc_formula) :
    T_6_jet_trunc_matrix_inv := by
  intro E _ _ d V F hV hF
  let W := V ∩ {p | (F p).det ≠ 0}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hDet := S_6_jet_trunc_matrix_inv_v1.detAnalytic F p (fun i j => hF i j p hp.1)
    exact Filter.inter_mem (hV.mem_nhds hp.1) (hDet.continuousAt.eventually_ne hp.2)
  have hInv : ∀ i j, AnalyticOnNhd ℂ (fun p => (F p)⁻¹ i j) W :=
    fun i j p hp => S_6_jet_trunc_matrix_inv_v1.invAnalytic F p
      (fun a b => hF a b p hp.1) hp.2 i j
  refine ⟨hW, hInv, ?_⟩
  intro x hx N
  let f : ℂ → Matrix (Fin d) (Fin d) ℂ := fun ε => F (ε, x)
  let g : ℂ → Matrix (Fin d) (Fin d) ℂ := fun ε => (f ε)⁻¹
  let A : Matrix (Fin d) (Fin d) (JetAlgebra N) :=
    fun i j => jetTrunc N (fun ε => f ε i j)
  let B : Matrix (Fin d) (Fin d) (JetAlgebra N) :=
    fun i j => jetTrunc N (fun ε => g ε i j)
  have hPair : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  have hf : ∀ i j, AnalyticAt ℂ (fun ε => f ε i j) 0 :=
    fun i j => (hF i j (0, x) hx.1).comp (f := fun ε => (ε, x)) hPair
  have hg : ∀ i j, AnalyticAt ℂ (fun ε => g ε i j) 0 :=
    fun i j => (hInv i j (0, x) hx).comp (f := fun ε => (ε, x)) hPair
  have hNear : ∀ᶠ ε in nhds (0 : ℂ), (f ε).det ≠ 0 :=
    (S_6_jet_trunc_matrix_inv_v1.detAnalytic f 0 hf).continuousAt.eventually_ne hx.2
  have hAB : A * B = 1 :=
    (hMul N d f g hf hg).symm.trans
      (S_6_jet_trunc_matrix_inv_v1.eventuallyOne hRemainder _ <|
        hNear.mono fun ε hε => Matrix.mul_nonsing_inv (f ε) (isUnit_iff_ne_zero.mpr hε))
  have hBA : B * A = 1 :=
    (hMul N d g f hg hf).symm.trans
      (S_6_jet_trunc_matrix_inv_v1.eventuallyOne hRemainder _ <|
        hNear.mono fun ε hε => Matrix.nonsing_inv_mul (f ε) (isUnit_iff_ne_zero.mpr hε))
  have hA : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hEq : B = A⁻¹ := by
    calc
      B = B * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), mul_one]
      _ = A⁻¹ := by rw [← mul_assoc, hBA, one_mul]
  refine ⟨hAB, hBA, hEq, ?_⟩
  intro i j k
  change jetCoeff N (A⁻¹ i j) k = _
  rw [← hEq]
  exact hCoeff N (fun ε => g ε i j) k

end ProjectiveTwistorEinsteinGerms.Cards
