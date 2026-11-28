module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_primitive_holomorphic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial
private abbrev Base := ℂ × ℂ

/-- Finite sums of holomorphic scalar functions times fixed x-polynomials.
This finite presentation avoids imposing any topology on all of D5Poly. -/
private inductive FH : (Base → D5Poly) → Prop where
  | term (h : Base → ℂ) (dh : Differentiable ℂ h) (p : D5Poly) : FH (fun z => h z • p)
  | add {f g} : FH f → FH g → FH (fun z => f z + g z)

private theorem constF (p : D5Poly) : FH (fun _ => p) := by
  simpa using FH.term (fun _ => 1) (differentiable_const _) p

private theorem holCoeff {F : Base → D5Poly} (hf : FH F) (e : Index →₀ ℕ) :
    Differentiable ℂ (fun z => (F z).coeff e) := by
  induction hf with
  | term h dh p => simpa [coeff_smul, Pi.mul_def] using dh.mul (differentiable_const (p.coeff e))
  | add _ _ hf hg => simpa [Pi.add_def] using hf.add hg

private theorem scalarF {F : Base → D5Poly} (hF : FH F) (h : Base → ℂ) (dh : Differentiable ℂ h) :
    FH (fun z => h z • F z) := by
  induction hF with
  | term g dg p => simpa [smul_smul] using FH.term (fun z => h z * g z) (dh.mul dg) p
  | add hf hg ihf ihg => simpa [smul_add] using FH.add ihf ihg

private theorem fixed_mul {F : Base → D5Poly} (hF : FH F) (p : D5Poly) :
    FH (fun z => p * F z) := by
  induction hF with
  | term h dh q => simpa [mul_smul_comm] using FH.term h dh (p*q)
  | add hf hg ihf ihg => simpa [mul_add] using FH.add ihf ihg

private theorem mulF {F G : Base → D5Poly} (hF : FH F) (hG : FH G) :
    FH (fun z => F z * G z) := by
  induction hF with
  | term h dh p => simpa [smul_mul_assoc] using scalarF (fixed_mul hG p) h dh
  | add hf hg ihf ihg => simpa [add_mul] using FH.add ihf ihg

private theorem linF {F : Base → D5Poly} (hF : FH F) (L : D5Poly →ₗ[ℂ] D5Poly) :
    FH (fun z => L (F z)) := by
  induction hF with
  | term h dh p => simpa using FH.term h dh (L p)
  | add hf hg ihf ihg => simpa using FH.add ihf ihg

private theorem shearF (a : Index) (k : Base → Index → ℂ)
    (hk : ∀ i, Differentiable ℂ (fun z => k z i)) {F : Base → D5Poly} (hF : FH F) :
    FH (fun z => wShear a (k z) (F z)) := by
  have fixed (p : D5Poly) : FH (fun z => wShear a (k z) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa [wShear] using constF (C c)
    | add p q hp hq => simpa using FH.add hp hq
    | mul_X p i hp =>
      have hX : FH (fun z => wShear a (k z) (X i)) := by
        by_cases h : i = a
        · simpa [wShear, h] using constF (X a)
        · simpa [wShear, h, MvPolynomial.C_mul'] using
            FH.add (constF (X i)) (FH.term (fun z => k z i) (hk i) (X a))
      simpa using mulF hp hX
  induction hF with
  | term h dh p => simpa using scalarF (fixed p) h dh
  | add hf hg ihf ihg => simpa using FH.add ihf ihg

private theorem finiteSum {J : Type} (I : Finset J) (F : J → Base → D5Poly) (hf : ∀ i ∈ I, FH (F i)) :
    FH (fun z => ∑ i ∈ I, F i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using constF 0
  | insert i I hi ih =>
    simpa [hi] using FH.add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem S_5_weighted_primitive_holomorphic_v1 : T_5_weighted_primitive_holomorphic := by
  intro A s e
  have spin (b : Bool) (i : Fin 2) (g : Base → ℂ) (hg : Differentiable ℂ g) :
      Differentiable ℂ (fun z => wSpin b (g z) i) := by
    unfold wSpin
    split <;> first | exact differentiable_const _ | exact hg
  have hk (i : Index) : Differentiable ℂ (fun z : Base => wNullFrame s z i) :=
    (spin s.1 i.1 Prod.fst differentiable_fst).mul (spin s.2 i.2 Prod.snd differentiable_snd)
  apply holCoeff _ e
  unfold wRayI2
  apply shearF _ _ (fun i => (hk i).neg)
  apply linF _ (wSliceI _)
  apply linF _ (wSliceI _)
  apply shearF _ _ hk
  unfold wTensorValue
  exact finiteSum _ _ fun i _ => finiteSum _ _ fun j _ =>
    FH.term _ ((hk i).mul (hk j)) (A i j)

end ProjectiveTwistorEinsteinGerms.Cards
