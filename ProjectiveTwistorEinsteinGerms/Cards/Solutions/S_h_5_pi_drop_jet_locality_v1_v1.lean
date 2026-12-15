module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_drop_jet_locality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators Topology

private def zeta : F1PhasePt → ℂ := fun q => q.1 2

private theorem analyticZeta (q : F1PhasePt) : AnalyticAt ℂ zeta q :=
  ((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private theorem analyticRef {q : F1PhasePt} (hz : zeta q ≠ 0) :
    AnalyticAt ℂ h5PiRefPhase q := by
  have y (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have p (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have h₁ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).1) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 0).div (y 2) hz
    · exact (y 1).div (y 2) hz
    · exact (y 2).inv hz
  have h₂ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).2) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 2).mul (p 0)
    · exact (y 2).mul (p 1)
    · exact (y 2).neg.mul (((y 0).mul (p 0)).add ((y 1).mul (p 1)) |>.add ((y 2).mul (p 2)))
  exact h₁.prod h₂

private theorem reflJet {q : F1PhasePt} {f : F1PhasePt → ℂ} (k : ℕ)
    (h : AnalyticAt ℂ f q) : h5JetEq k q f f := ⟨h,h,fun _ _ => rfl⟩

private theorem jetLe {q : F1PhasePt} {f g : F1PhasePt → ℂ} {k l : ℕ}
    (hle : l ≤ k) (h : h5JetEq k q f g) : h5JetEq l q f g :=
  ⟨h.1,h.2.1,fun j hj => h.2.2 j (hj.trans hle)⟩

private theorem jetMul (jet : T_h_5_finite_analytic_jets_v1) {q : F1PhasePt}
    {k : ℕ} {f f' g g' : F1PhasePt → ℂ}
    (hf : h5JetEq k q f f') (hg : h5JetEq k q g g') :
    h5JetEq k q (fun u => f u * g u) (fun u => f' u * g' u) := by
  have h := (jet F1PhasePt ℂ ℂ).2.2.2.2 k q f f' g g' hf hg
  have a (x : ℂ × ℂ) : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1*x.2) x :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x).mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)
  exact (jet F1PhasePt (ℂ × ℂ) ℂ).2.2.2.1 k q _ _ _ _ h
    ⟨a _,a _,fun _ _ => rfl⟩

private theorem jetAdd (jet : T_h_5_finite_analytic_jets_v1) {q : F1PhasePt}
    {k : ℕ} {f f' g g' : F1PhasePt → ℂ}
    (hf : h5JetEq k q f f') (hg : h5JetEq k q g g') :
    h5JetEq k q (fun u => f u + g u) (fun u => f' u + g' u) := by
  have h := (jet F1PhasePt ℂ ℂ).2.2.2.2 k q f f' g g' hf hg
  have a (x : ℂ × ℂ) : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1+x.2) x :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x).add
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)
  exact (jet F1PhasePt (ℂ × ℂ) ℂ).2.2.2.1 k q _ _ _ _ h
    ⟨a _,a _,fun _ _ => rfl⟩

private theorem jetSum (jet : T_h_5_finite_analytic_jets_v1)
    {ι : Type} {q : F1PhasePt} {k : ℕ} {s : Finset ι} {f g : ι → F1PhasePt → ℂ}
    (h : ∀ i ∈ s, h5JetEq k q (f i) (g i)) :
    h5JetEq k q (fun u => ∑ i ∈ s, f i u) (fun u => ∑ i ∈ s, g i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using reflJet (q := q) k (f := fun _ => 0) analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact jetAdd jet (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private def DD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) :=
  fderiv ℂ f q v

private theorem jetIter (jet : T_h_5_finite_analytic_jets_v1) {q : F1PhasePt}
    (v : F1PhasePt) (n : ℕ) {k : ℕ} {f g : F1PhasePt → ℂ}
    (h : h5JetEq (k+n) q f g) : h5JetEq k q ((DD v)^[n] f) ((DD v)^[n] g) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hp := ih (k := k+1)
      (show h5JetEq (k+1+n) q f g from by rw [show k+1+n=k+(n+1) by omega]; exact h)
    exact (jet F1PhasePt ℂ ℂ).2.2.1 k q v _ _ hp

private theorem jetMulti (jet : T_h_5_finite_analytic_jets_v1) {q : F1PhasePt}
    (v : Fin 3 → F1PhasePt) (α : Fin 3 → ℕ) {k : ℕ} {f g : F1PhasePt → ℂ}
    (h : h5JetEq (k+α 0+α 1+α 2) q f g) :
    h5JetEq k q
      ((DD (v 2))^[α 2] ((DD (v 1))^[α 1] ((DD (v 0))^[α 0] f)))
      ((DD (v 2))^[α 2] ((DD (v 1))^[α 1] ((DD (v 0))^[α 0] g))) := by
  have h0 : h5JetEq ((k+α 2+α 1)+α 0) q f g := by
    rw [show k+α 2+α 1+α 0=k+α 0+α 1+α 2 by omega]
    exact h
  exact jetIter jet (v 2) (α 2) (jetIter jet (v 1) (α 1) (jetIter jet (v 0) (α 0) h0))

private theorem prodRight (jet : T_h_5_finite_analytic_jets_v1)
    (k : ℕ) (q : F1PhasePt) (P Q R : F1DropSym)
    (hP : ∀ r ≤ k, AnalyticAt ℂ (f1Piece P r) q) (hQR : h5DropJetEq k q Q R) :
    h5DropJetEq k q (f1DropProd P Q) (f1DropProd P R) := by
  intro j hj
  unfold f1Piece f1DropProd
  refine jetSum jet (fun r hr => jetSum jet (fun s hs => ?_))
  unfold f1MultiSum
  refine jetSum jet (fun a ha => jetSum jet (fun b hb => ?_))
  let α : Fin 3 → ℕ := ![a,b,j-r-s-a-b]
  change h5JetEq (k-j) q
    (fun u => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) u *
      f1IterY α (f1Piece Q s) u)
    (fun u => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) u *
      f1IterY α (f1Piece R s) u)
  simp only [Finset.mem_range] at hr hs ha hb
  have hα : α 0 + α 1 + α 2 = j-r-s := by change a+b+(j-r-s-a-b) = _; omega
  have hle : k-j + α 0 + α 1 + α 2 ≤ k-s := by omega
  have hY : h5JetEq (k-j) q (f1IterY α (f1Piece Q s)) (f1IterY α (f1Piece R s)) :=
    jetMulti jet (fun i => (Pi.single i 1,0)) α (jetLe hle (hQR s (by omega)))
  have hP' : h5JetEq (k-j) q (f1IterP α (f1Piece P r)) (f1IterP α (f1Piece P r)) :=
    jetMulti jet (fun i => (0,Pi.single i 1)) α (reflJet _ (hP r (by omega)))
  exact jetMul jet (jetMul jet (reflJet _ analyticAt_const) hP') hY

private theorem refJet (jet : T_h_5_finite_analytic_jets_v1)
    (k : ℕ) (q : F1PhasePt) (m : ℤ) (P Q : F1DropSym) (hz : zeta q ≠ 0)
    (hPQ : h5DropJetEq k (h5PiRefPhase q) P Q) :
    h5DropJetEq k q (h5PiRefDrop m P) (h5PiRefDrop m Q) := by
  intro j hj
  unfold f1Piece h5PiRefDrop
  refine jetSum jet (fun r hr => ?_)
  simp only [Finset.mem_range] at hr
  have hle : k-j+(j-r) ≤ k-r := by omega
  have hd := jetIter jet (0,Pi.single 2 1) (j-r) (jetLe hle (hPQ r (by omega)))
  have hc : h5JetEq (k-j) q (fun u =>
      (f1DP 2)^[j-r] (f1Piece P r) (h5PiRefPhase u)) (fun u =>
        (f1DP 2)^[j-r] (f1Piece Q r) (h5PiRefPhase u)) :=
    (jet F1PhasePt F1PhasePt ℂ).2.2.2.1 _ _ _ _ _ _
      ⟨analyticRef hz,analyticRef hz,fun _ _ => rfl⟩ hd
  exact jetMul jet (reflJet _ (((analyticZeta q).neg.pow (j-r)).mul analyticAt_const)) hc

theorem S_h_5_pi_drop_jet_locality_v1_v1 (jet : T_h_5_finite_analytic_jets_v1) : T_h_5_pi_drop_jet_locality_v1 := by
  exact ⟨prodRight jet,refJet jet⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
