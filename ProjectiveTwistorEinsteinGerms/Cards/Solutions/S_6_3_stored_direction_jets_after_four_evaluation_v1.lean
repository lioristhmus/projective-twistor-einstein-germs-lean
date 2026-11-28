module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_direction_jets_after_four_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter

open scoped Topology

private theorem angleJet_congr (N : ℕ) {f g : ℂ → ℂ} (eq : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [ampTaylorCoeff,eq.iteratedDeriv_eq n]

/-- Substitute the two actual four-evaluation inverses after comparing
the old directions at fixed physical launch points. The spatial germ is
at the specified retained angle, which may lie on the bidisc boundary. -/
private theorem storedDirectionJets_after_fourEvaluation
    (comp : T_6_jet_multivariate_comp_vec) (N : ℕ) (i : K5Chart) (q : K5Dir)
    (Yf Yc : ℂ → StoredRayTuple ℂ) (Uf Uc : ℂ × (Point × K5Dir) → K5Dir) :
    let If := fun z : ℂ × Point => storedEval (Yf z.1) true z.2
    let Ic := fun z : ℂ × Point => storedEval (Yc z.1) true z.2
    let b : Point × K5Dir := (0,q)
    If (0,0) = 0 → AnalyticAt ℂ If (0,0) → AnalyticAt ℂ Ic (0,0) →
    AnalyticAt ℂ Uf (0,b) → AnalyticAt ℂ Uc (0,b) →
    (∀ᶠ x : Point in 𝓝 0, jetTruncVec N (fun ε => If (ε,x)) = jetTruncVec N (fun ε => Ic (ε,x))) →
    (∀ᶠ p : Point × K5Dir in 𝓝 b, jetTruncVec N (fun ε => Uf (ε,p)) = jetTruncVec N (fun ε => Uc (ε,p))) →
    (∀ᶠ z : ℂ × (Point × K5Dir) in 𝓝 (0,b),
      Uf (z.1,If (z.1,z.2.1),z.2.2) = fun j => Yf z.1 (.graphDirectionInverse i j) z.2) →
    (∀ᶠ z : ℂ × (Point × K5Dir) in 𝓝 (0,b),
      Uc (z.1,Ic (z.1,z.2.1),z.2.2) = fun j => Yc z.1 (.graphDirectionInverse i j) z.2) →
    ∀ᶠ p : Point × K5Dir in 𝓝 b, ∀ j,
      jetTrunc N (fun ε => Yf ε (.graphDirectionInverse i j) p) =
        jetTrunc N (fun ε => Yc ε (.graphDirectionInverse i j) p) := by
  intro If Ic b mark aIf aIc aUf aUc endEq rawEq restoreF restoreC
  let ins := fun p : Point × K5Dir => ((0 : ℂ),p)
  let spatial := fun p : Point × K5Dir => ((0 : ℂ),p.1)
  let through := fun p : Point × K5Dir => (If (spatial p),p.2)
  have aSpatial : AnalyticAt ℂ spatial b := analyticAt_const.prod analyticAt_fst
  have hThrough : AnalyticAt ℂ through b :=
    (AnalyticAt.comp_of_eq (g := If) (f := spatial) (x := b) aIf aSpatial rfl).prod analyticAt_snd
  have through0 : through b = b := Prod.ext mark rfl
  have h : Tendsto through (𝓝 b) (𝓝 b) := by
    simpa only [through0] using hThrough.continuousAt.tendsto
  have p0 : Tendsto ins (𝓝 b) (𝓝 ((0 : ℂ),b)) :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt ins b).tendsto
  have model : Tendsto spatial (𝓝 b) (𝓝 ((0 : ℂ),(0 : Point))) := aSpatial.continuousAt.tendsto
  filter_upwards [model.eventually aIf.eventually_analyticAt,model.eventually aIc.eventually_analyticAt,
    (p0.comp h).eventually aUf.eventually_analyticAt,(p0.comp h).eventually aUc.eventually_analyticAt,
    continuous_fst.continuousAt.tendsto.eventually endEq,h.eventually rawEq.eventually_nhds,
    p0.eventually restoreF.eventually_nhds,p0.eventually restoreC.eventually_nhds]
    with p aF aC uF uC ends raw retF retC
  let xF := fun ε => If (ε,p.1)
  let xC := fun ε => Ic (ε,p.1)
  let F := fun z : ℂ × Point => Uf (z.1,z.2,p.2)
  let C := fun z : ℂ × Point => Uc (z.1,z.2,p.2)
  have aXF : AnalyticAt ℂ xF 0 := aF.comp (f := fun ε => (ε,p.1)) (analyticAt_id.prod analyticAt_const)
  have aXC : AnalyticAt ℂ xC 0 := aC.comp (f := fun ε => (ε,p.1)) (analyticAt_id.prod analyticAt_const)
  have aF' : AnalyticAt ℂ F (0,xF 0) :=
    AnalyticAt.comp_of_eq (g := Uf) (f := fun z : ℂ × Point => (z.1,z.2,p.2))
      (x := ((0 : ℂ),xF 0)) uF (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  have aC' : AnalyticAt ℂ C (0,xF 0) :=
    AnalyticAt.comp_of_eq (g := Uc) (f := fun z : ℂ × Point => (z.1,z.2,p.2))
      (x := ((0 : ℂ),xF 0)) uC (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  have slot : ContinuousAt (fun x : Point => (x,p.2)) (xF 0) :=
    continuousAt_id.prodMk continuousAt_const
  have equal := comp Index (Fin 2) N F C xF xC aXF aXC aF' aC' (slot.tendsto.eventually raw) ends
  have line : ContinuousAt (fun ε : ℂ => (ε,p)) 0 := continuousAt_id.prodMk continuousAt_const
  intro j
  have ef : (fun ε => F (ε,xF ε) j) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => Yf ε (.graphDirectionInverse i j) p) :=
    (line.tendsto.eventually retF).mono fun _ r => congrFun r j
  have ec : (fun ε => C (ε,xC ε) j) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => Yc ε (.graphDirectionInverse i j) p) :=
    (line.tendsto.eventually retC).mono fun _ r => congrFun r j
  exact (angleJet_congr N ef).symm.trans ((congrFun equal j).trans (angleJet_congr N ec))

/-- The card `T_6_3_stored_direction_jets_after_four_evaluation`. -/
theorem S_6_3_stored_direction_jets_after_four_evaluation_v1
    (h1 : T_6_jet_multivariate_comp_vec) :
    T_6_3_stored_direction_jets_after_four_evaluation := by
  unfold T_6_3_stored_direction_jets_after_four_evaluation
  intro N i q Yf Yc Uf Uc
  exact @storedDirectionJets_after_fourEvaluation h1 N i q Yf Yc Uf Uc

end ProjectiveTwistorEinsteinGerms.Cards
