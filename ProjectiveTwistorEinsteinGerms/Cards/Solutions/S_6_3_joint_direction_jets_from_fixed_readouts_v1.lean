module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_joint_direction_jets_from_fixed_readouts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter

open scoped Topology

private theorem selectedVectorJet_congr {ι : Type} (N : ℕ) {f g : ℂ → ι → ℂ}
    (eq : f =ᶠ[𝓝 0] g) : jetTruncVec N f = jetTruncVec N g := by
  funext j
  have e : (fun ε => f ε j) =ᶠ[𝓝 0] (fun ε => g ε j) := eq.mono fun _ h => congrFun h j
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [ampTaylorCoeff,e.iteratedDeriv_eq n]

private theorem inverseSelectionJet_at_fixed_point
    {ι : Type} [Fintype ι] (compVec : T_6_jet_multivariate_comp_vec)
    (residueRead : T_6_jet_trunc_residue)
    (N : ℕ) (A B I : ℂ × (ι → ℂ) → ι → ℂ) (u : ℂ → ι → ℂ) (q : ι → ℂ)
    (au : AnalyticAt ℂ u 0) (aA : AnalyticAt ℂ A (0,u 0)) (aB : AnalyticAt ℂ B (0,u 0))
    (aI : AnalyticAt ℂ I (0,q))
    (fixed : ∀ᶠ v in 𝓝 (u 0), jetTruncVec N (fun ε => A (ε,v)) =
      jetTruncVec N (fun ε => B (ε,v)))
    (right : (fun ε => A (ε,u ε)) =ᶠ[𝓝 0] fun _ => q)
    (undo : (fun ε => I (ε,B (ε,u ε))) =ᶠ[𝓝 0] u) :
    jetTruncVec N u = jetTruncVec N (fun ε => I (ε,q)) := by
  let y := fun ε => B (ε,u ε)
  have yJet : jetTruncVec N y = jetTruncVec N (fun _ => q) :=
    (compVec ι ι N A B u u au au aA aB fixed rfl).symm.trans (selectedVectorJet_congr N right)
  have y0 : y 0 = q := by
    funext j
    exact (residueRead N (fun ε => y ε j)).symm.trans
      ((congrArg (residue N) (congrFun yJet j)).trans (residueRead N (fun _ => q j)))
  have ay : AnalyticAt ℂ y 0 := aB.comp (f := fun ε => (ε,u ε)) (analyticAt_id.prod au)
  have atI : AnalyticAt ℂ I (0,y 0) := by rw [y0]; exact aI
  exact (selectedVectorJet_congr N undo).symm.trans
    (compVec ι ι N I I y (fun _ => q) ay analyticAt_const atI atI
      (Eventually.of_forall fun _ => rfl) yJet)

/-- Two actual angular selections of joint material readouts have the same
jets if their fixed-argument readouts agree and their central old direction
agrees. This compares every component of the readout at the moving angles. -/
private theorem jointDirectionJets_from_fixed_readouts (analyticLocalRightOfLeft : T_6_3_analytic_local_right_of_left)
    {X ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [CompleteSpace X] [Fintype ι] [Fintype κ]
    (compVec : T_6_jet_multivariate_comp_vec) (residueRead : T_6_jet_trunc_residue) (N : ℕ)
    (zF zC : ℂ × (X × (ι → ℂ)) → κ → ℂ) (uF uC : ℂ × (X × (ι → ℂ)) → ι → ℂ)
    (angle : ι → κ) (x₀ : X) (q₀ u₀ : ι → ℂ)
    (aF : AnalyticAt ℂ zF (0,x₀,u₀)) (aC : AnalyticAt ℂ zC (0,x₀,u₀))
    (auF : AnalyticAt ℂ uF (0,x₀,q₀)) (auC : AnalyticAt ℂ uC (0,x₀,q₀))
    (originF : uF (0,x₀,q₀) = u₀) (originC : uC (0,x₀,q₀) = u₀)
    (rightF : ∀ᶠ z : ℂ × (X × (ι → ℂ)) in 𝓝 (0,x₀,q₀),
      (fun j => zF (z.1,z.2.1,uF z) (angle j)) = z.2.2)
    (rightC : ∀ᶠ z : ℂ × (X × (ι → ℂ)) in 𝓝 (0,x₀,q₀),
      (fun j => zC (z.1,z.2.1,uC z) (angle j)) = z.2.2)
    (fixed : ∀ᶠ p : X × (ι → ℂ) in 𝓝 (x₀,u₀),
      jetTruncVec N (fun ε => zF (ε,p)) = jetTruncVec N (fun ε => zC (ε,p))) :
    ∀ᶠ p : X × (ι → ℂ) in 𝓝 (x₀,q₀),
      jetTruncVec N (fun ε => uF (ε,p)) = jetTruncVec N (fun ε => uC (ε,p)) ∧
      jetTruncVec N (fun ε => zF (ε,p.1,uF (ε,p))) =
        jetTruncVec N (fun ε => zC (ε,p.1,uC (ε,p))) := by
  let b : ℂ × (X × (ι → ℂ)) := (0,x₀,q₀)
  let c : ℂ × (X × (ι → ℂ)) := (0,x₀,u₀)
  let source := fun p : ℂ × (X × (ι → ℂ)) => (p.1,p.2.1,uC p)
  let target := fun p : ℂ × (X × (ι → ℂ)) => (p.1,p.2.1,fun j => zC p (angle j))
  let moveF := fun p : ℂ × (X × (ι → ℂ)) => (p.1,p.2.1,uF p)
  let spatialF := fun p : X × (ι → ℂ) => (p.1,uF (0,p))
  let ins := fun p : X × (ι → ℂ) => ((0 : ℂ),p)
  have space {p : ℂ × (X × (ι → ℂ))} :
      AnalyticAt ℂ (fun p : ℂ × (X × (ι → ℂ)) => p.2.1) p :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have src : AnalyticAt ℂ source b := analyticAt_fst.prod (space.prod auC)
  have sb : source b = c := Prod.ext rfl (Prod.ext rfl originC)
  have aT : AnalyticAt ℂ target c := by
    refine analyticAt_fst.prod (space.prod (analyticAt_pi_iff.mpr fun j => ?_))
    exact analyticAt_pi_iff.mp aC (angle j)
  have left := analyticLocalRightOfLeft source target b src (sb.symm ▸ aT)
    (rightC.mono fun z h => Prod.ext rfl (Prod.ext rfl h))
  rw [sb] at left
  have abF : AnalyticAt ℂ moveF b := analyticAt_fst.prod (space.prod auF)
  have mb : moveF b = c := Prod.ext rfl (Prod.ext rfl originF)
  have moveAt : Tendsto moveF (𝓝 b) (𝓝 c) := by simpa only [mb] using abF.continuousAt.tendsto
  have insAt : Tendsto ins (𝓝 (x₀,q₀)) (𝓝 b) :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt ins (x₀,q₀)).tendsto
  have spAt : Tendsto spatialF (𝓝 (x₀,q₀)) (𝓝 (x₀,u₀)) :=
    (continuous_snd.continuousAt : ContinuousAt Prod.snd c).tendsto.comp (moveAt.comp insAt)
  filter_upwards [(moveAt.comp insAt).eventually aF.eventually_analyticAt,
    (moveAt.comp insAt).eventually aC.eventually_analyticAt,
    insAt.eventually auF.eventually_analyticAt,insAt.eventually auC.eventually_analyticAt,
    spAt.eventually fixed.eventually_nhds,insAt.eventually rightF.eventually_nhds,
    insAt.eventually (moveAt.eventually left).eventually_nhds]
    with p hF hC huF huC eq solves undo
  let z₁ := fun z : ℂ × (ι → ℂ) => zF (z.1,p.1,z.2)
  let z₂ := fun z : ℂ × (ι → ℂ) => zC (z.1,p.1,z.2)
  let u₁ := fun ε => uF (ε,p)
  let u₂ := fun ε => uC (ε,p)
  let A := fun z : ℂ × (ι → ℂ) => fun j => z₁ z (angle j)
  let B := fun z : ℂ × (ι → ℂ) => fun j => z₂ z (angle j)
  let I := fun z : ℂ × (ι → ℂ) => uC (z.1,p.1,z.2)
  have a₁ : AnalyticAt ℂ z₁ (0,u₁ 0) :=
    AnalyticAt.comp_of_eq (g := zF) (f := fun z : ℂ × (ι → ℂ) => (z.1,p.1,z.2))
      (x := ((0 : ℂ),u₁ 0)) hF (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have a₂ : AnalyticAt ℂ z₂ (0,u₁ 0) :=
    AnalyticAt.comp_of_eq (g := zC) (f := fun z : ℂ × (ι → ℂ) => (z.1,p.1,z.2))
      (x := ((0 : ℂ),u₁ 0)) hC (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have ha : AnalyticAt ℂ A (0,u₁ 0) :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp a₁ (angle j)
  have hb : AnalyticAt ℂ B (0,u₁ 0) :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp a₂ (angle j)
  have aI : AnalyticAt ℂ I (0,p.2) :=
    AnalyticAt.comp_of_eq (g := uC) (f := fun z : ℂ × (ι → ℂ) => (z.1,p.1,z.2))
      (x := ((0 : ℂ),p.2)) huC (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have line : AnalyticAt ℂ (fun ε : ℂ => (ε,p)) 0 := analyticAt_id.prod analyticAt_const
  have u₁a : AnalyticAt ℂ u₁ 0 := huF.comp (f := fun ε => (ε,p)) line
  have u₂a : AnalyticAt ℂ u₂ 0 := huC.comp (f := fun ε => (ε,p)) line
  have fixedAt : ∀ᶠ v in 𝓝 (u₁ 0), jetTruncVec N (fun ε => z₁ (ε,v)) =
      jetTruncVec N (fun ε => z₂ (ε,v)) := by
    have const : ContinuousAt (fun v : ι → ℂ => (p.1,v)) (u₁ 0) :=
      continuousAt_const.prodMk continuousAt_id
    exact const.tendsto.eventually eq
  have dirs : jetTruncVec N u₁ = jetTruncVec N u₂ :=
    inverseSelectionJet_at_fixed_point compVec residueRead N A B I u₁ p.2 u₁a ha hb aI
      (fixedAt.mono fun v h => funext fun j => congrFun h (angle j))
      (line.continuousAt.tendsto.eventually solves)
      ((line.continuousAt.tendsto.eventually undo).mono fun _ h =>
        congrArg (fun z : ℂ × (X × (ι → ℂ)) => z.2.2) h)
  exact ⟨dirs,compVec ι κ N z₁ z₂ u₁ u₂ u₁a u₂a a₁ a₂ fixedAt dirs⟩

/-- The card `T_6_3_joint_direction_jets_from_fixed_readouts`. -/
theorem S_6_3_joint_direction_jets_from_fixed_readouts_v1
    (h1 : T_6_3_analytic_local_right_of_left)
    (h2 : T_6_jet_multivariate_comp_vec)
    (h3 : T_6_jet_trunc_residue) :
    T_6_3_joint_direction_jets_from_fixed_readouts := by
  unfold T_6_3_joint_direction_jets_from_fixed_readouts
  intro X ι κ x_4 x_5 x_6 x_7 x_8 x_9 N zF zC uF uC angle x₀ q₀ u₀ aF aC auF auC originF originC rightF rightC fixed
  exact @jointDirectionJets_from_fixed_readouts h1 X ι κ x_4 x_5 x_6 x_7 x_8 x_9 h2 h3 N zF zC uF uC angle x₀ q₀ u₀ aF aC auF auC originF originC rightF rightC fixed

end ProjectiveTwistorEinsteinGerms.Cards
