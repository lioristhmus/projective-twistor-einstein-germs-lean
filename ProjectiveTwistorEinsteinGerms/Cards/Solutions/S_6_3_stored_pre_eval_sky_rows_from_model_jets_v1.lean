module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_pre_eval_sky_rows_from_model_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_joint_direction_jets_from_fixed_readouts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem materialScalarJet_congr (N : ℕ) {f g : ℂ → ℂ}
    (eq : f =ᶠ[𝓝 0] g) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [ampTaylorCoeff,eq.iteratedDeriv_eq n]

private theorem materialScalarJet_of_modelHit
    (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) (f c : ℂ → P9Pt)
    (af : AnalyticAt ℂ f 0) (ac : AnalyticAt ℂ c 0)
    (eq : jetTruncVec N f = jetTruncVec N c) :
    jetTrunc N (fun ε => k5GraphU (f ε)) = jetTrunc N (fun ε => k5GraphU (c ε)) := by
  let F := fun j ε => f ε j
  let C := fun j ε => c ε j
  have df (j : Fin 5) : AnalyticAt ℂ (F j) 0 := analyticAt_pi_iff.mp af j
  have dc (j : Fin 5) : AnalyticAt ℂ (C j) 0 := analyticAt_pi_iff.mp ac j
  have matchJet (j : Fin 5) : jetTrunc N (F j) = jetTrunc N (C j) := congrFun eq j
  change jetTrunc N (fun ε => F 0 ε + F 2 ε * F 1 ε) =
    jetTrunc N (fun ε => C 0 ε + C 2 ε * C 1 ε)
  rw [(ringJet N (F 0) (fun ε => F 2 ε * F 1 ε) (df 0) ((df 2).fun_mul (df 1))).1,
      (ringJet N (C 0) (fun ε => C 2 ε * C 1 ε) (dc 0) ((dc 2).fun_mul (dc 1))).1,
      (ringJet N (F 2) (F 1) (df 2) (df 1)).2.1,(ringJet N (C 2) (C 1) (dc 2) (dc 1)).2.1,
      matchJet 0,matchJet 2,matchJet 1]

/-- Compare the stored graph and the selected angle at the same physical launch
before substituting the marked four-evaluation inverse. -/
private theorem storedPreEvalSkyRows_from_modelJets (jointDirectionJets_from_fixed_readouts : (open Amplitude Filter in open scoped Topology in ∀ {X : Type}, ∀ {ι : Type}, ∀ {κ : Type}, ∀ [NormedAddCommGroup X], ∀ [NormedSpace ℂ X], ∀ [FiniteDimensional ℂ X], ∀ [CompleteSpace X], ∀ [Fintype ι], ∀ [Fintype κ], (T_6_jet_multivariate_comp_vec) → (T_6_jet_trunc_residue) → ∀ (N : ℕ), ∀ (zF : ℂ × (X × (ι → ℂ)) → κ → ℂ), ∀ (zC : ℂ × (X × (ι → ℂ)) → κ → ℂ), ∀ (uF : ℂ × (X × (ι → ℂ)) → ι → ℂ), ∀ (uC : ℂ × (X × (ι → ℂ)) → ι → ℂ), ∀ (angle : ι → κ), ∀ (x₀ : X), ∀ (q₀ : ι → ℂ), ∀ (u₀ : ι → ℂ), (AnalyticAt ℂ zF (0,x₀,u₀)) → (AnalyticAt ℂ zC (0,x₀,u₀)) → (AnalyticAt ℂ uF (0,x₀,q₀)) → (AnalyticAt ℂ uC (0,x₀,q₀)) → (uF (0,x₀,q₀) = u₀) → (uC (0,x₀,q₀) = u₀) → (∀ᶠ z : ℂ × (X × (ι → ℂ)) in 𝓝 (0,x₀,q₀),
      (fun j => zF (z.1,z.2.1,uF z) (angle j)) = z.2.2) → (∀ᶠ z : ℂ × (X × (ι → ℂ)) in 𝓝 (0,x₀,q₀),
      (fun j => zC (z.1,z.2.1,uC z) (angle j)) = z.2.2) → (∀ᶠ p : X × (ι → ℂ) in 𝓝 (x₀,u₀),
      jetTruncVec N (fun ε => zF (ε,p)) = jetTruncVec N (fun ε => zC (ε,p))) → ∀ᶠ p : X × (ι → ℂ) in 𝓝 (x₀,q₀),
      jetTruncVec N (fun ε => uF (ε,p)) = jetTruncVec N (fun ε => uC (ε,p)) ∧
      jetTruncVec N (fun ε => zF (ε,p.1,uF (ε,p))) =
        jetTruncVec N (fun ε => zC (ε,p.1,uC (ε,p)))))
    (comp : T_6_jet_multivariate_comp_vec) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) (i : K5Chart) (q : K5Dir)
    (Yf Yc : ℂ → StoredRayTuple ℂ) (Zf Zc : ℂ × (Point × K5Dir) → P9Pt) :
    let b := ((0 : ℂ),(0 : Point),q)
    let Uf := fun z : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Yf z.1) i z.2.1 z.2.2
    let Uc := fun z : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Yc z.1) i z.2.1 z.2.2
    AnalyticAt ℂ Zf (0,(0 : Point),-q) → AnalyticAt ℂ Zc (0,(0 : Point),-q) →
    AnalyticAt ℂ Uf b → AnalyticAt ℂ Uc b → Uf b = -q → Uc b = -q →
    (∀ᶠ p : Point × K5Dir in 𝓝 (0,-q),
      jetTruncVec N (fun ε => Zf (ε,p)) = jetTruncVec N (fun ε => Zc (ε,p))) →
    (∀ᶠ z in 𝓝 b, let w := Zf (z.1,z.2.1,Uf z)
      w 2 = z.2.2 0 ∧ w 4 = z.2.2 1 ∧ Yf z.1 (.graphBeforeEvaluation i) z.2 = k5GraphU w) →
    (∀ᶠ z in 𝓝 b, let w := Zc (z.1,z.2.1,Uc z)
      w 2 = z.2.2 0 ∧ w 4 = z.2.2 1 ∧ Yc z.1 (.graphBeforeEvaluation i) z.2 = k5GraphU w) →
    ∀ᶠ p : Point × K5Dir in 𝓝 (0,q),
      jetTruncVec N (fun ε => Uf (ε,p)) = jetTruncVec N (fun ε => Uc (ε,p)) ∧
      jetTrunc N (fun ε => Yf ε (.graphBeforeEvaluation i) p) =
        jetTrunc N (fun ε => Yc ε (.graphBeforeEvaluation i) p) := by
  intro b Uf Uc aZf aZc aUf aUc markF markC fixed fEq cEq
  let iAngle : Fin 2 → Fin 5 := ![2,4]
  have fRight : ∀ᶠ z in 𝓝 b, (fun j => Zf (z.1,z.2.1,Uf z) (iAngle j)) = z.2.2 := by
    filter_upwards [fEq] with z h
    funext j
    fin_cases j
    · exact h.1
    · exact h.2.1
  have cRight : ∀ᶠ z in 𝓝 b, (fun j => Zc (z.1,z.2.1,Uc z) (iAngle j)) = z.2.2 := by
    filter_upwards [cEq] with z h
    funext j
    fin_cases j
    · exact h.1
    · exact h.2.1
  have all := jointDirectionJets_from_fixed_readouts comp res N Zf Zc Uf Uc iAngle 0 q (-q)
    aZf aZc aUf aUc markF markC fRight cRight fixed
  let F := fun t : ℂ × (Point × K5Dir) => Zf (t.1,t.2.1,Uf t)
  let C := fun t : ℂ × (Point × K5Dir) => Zc (t.1,t.2.1,Uc t)
  have space : AnalyticAt ℂ (fun t : ℂ × (Point × K5Dir) => t.2.1) b :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have af : AnalyticAt ℂ F b :=
    AnalyticAt.comp_of_eq (g := Zf) (f := fun t : ℂ × (Point × K5Dir) => (t.1,t.2.1,Uf t))
      (x := b) aZf (analyticAt_fst.prod (space.prod aUf)) (Prod.ext rfl (Prod.ext rfl markF))
  have ac : AnalyticAt ℂ C b :=
    AnalyticAt.comp_of_eq (g := Zc) (f := fun t : ℂ × (Point × K5Dir) => (t.1,t.2.1,Uc t))
      (x := b) aZc (analyticAt_fst.prod (space.prod aUc)) (Prod.ext rfl (Prod.ext rfl markC))
  let ins := fun p : Point × K5Dir => ((0 : ℂ),p)
  have at0 : Tendsto ins (𝓝 (0,q)) (𝓝 b) :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt ins (0,q)).tendsto
  filter_upwards [all,at0.eventually af.eventually_analyticAt,at0.eventually ac.eventually_analyticAt,
    at0.eventually fEq.eventually_nhds,at0.eventually cEq.eventually_nhds] with p jets f c hf hc
  have line : AnalyticAt ℂ (fun ε : ℂ => (ε,p)) 0 := analyticAt_id.prod analyticAt_const
  have fg : (fun ε => Yf ε (.graphBeforeEvaluation i) p) =ᶠ[𝓝 0] fun ε => k5GraphU (F (ε,p)) :=
    (line.continuousAt.tendsto.eventually hf).mono fun _ h => h.2.2
  have cg : (fun ε => Yc ε (.graphBeforeEvaluation i) p) =ᶠ[𝓝 0] fun ε => k5GraphU (C (ε,p)) :=
    (line.continuousAt.tendsto.eventually hc).mono fun _ h => h.2.2
  have model := materialScalarJet_of_modelHit ringJet N (fun ε => F (ε,p)) (fun ε => C (ε,p))
    (f.comp (f := fun ε => (ε,p)) line) (c.comp (f := fun ε => (ε,p)) line) jets.2
  exact ⟨jets.1,(materialScalarJet_congr N fg).trans (model.trans (materialScalarJet_congr N cg).symm)⟩

/-- The card `T_6_3_stored_pre_eval_sky_rows_from_model_jets`. -/
theorem S_6_3_stored_pre_eval_sky_rows_from_model_jets_v1
    (h1 : T_6_3_joint_direction_jets_from_fixed_readouts)
    (h2 : T_6_jet_multivariate_comp_vec)
    (h3 : T_6_jet_trunc_residue)
    (h4 : T_6_jet_trunc_ring_hom) :
    T_6_3_stored_pre_eval_sky_rows_from_model_jets := by
  unfold T_6_3_stored_pre_eval_sky_rows_from_model_jets
  intro N i q Yf Yc Zf Zc
  exact @storedPreEvalSkyRows_from_modelJets (by unfold T_6_3_joint_direction_jets_from_fixed_readouts at h1; intro a1 a2 a3 a4 a5 a6 a7 a8 a9 _c10 _c11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29; exact @h1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29) h2 h3 h4 N i q Yf Yc Zf Zc

end ProjectiveTwistorEinsteinGerms.Cards
