module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_real_moser_path_endpoint_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_ode_field_uniform_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set Metric

open scoped Topology

private theorem scalarMoserCoeffSub {f g : ℂ → ℂ} (a : AnalyticAt ℂ f 0)
    (b : AnalyticAt ℂ g 0) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [iteratedDeriv_fun_sub a.contDiffAt b.contDiffAt, smul_sub]

private theorem vectorAmpDifferenceCoeff (reads : T_6_jet_coeff_trunc_formula)
    (clm : T_6_jet_coeff_clm_comp) (N : ℕ) (f g : ℂ → P9Pt)
    (a : AnalyticAt ℂ f 0) (b : AnalyticAt ℂ g 0) (eqn : jetTruncVec N f = jetTruncVec N g)
    (k : ℕ) (hk : k ≤ N) : ampTaylorCoeff (fun ε => f ε - g ε) k = 0 := by
  funext j
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j
  have eq' := congrArg (fun y => jetCoeff N y k) (congrFun eqn j)
  change jetCoeff N (jetTrunc N (fun ε => L (f ε))) k = jetCoeff N (jetTrunc N (fun ε => L (g ε))) k at eq'
  rw [reads,reads,ite_eq_left hk,ite_eq_left hk] at eq'
  change L (ampTaylorCoeff (fun ε => f ε - g ε) k) = 0
  rw [← clm P9Pt ℂ L (fun ε => f ε - g ε) (a.fun_sub b) k]
  simp only [map_sub]
  have subCoeff : ampTaylorCoeff (fun ε => L (f ε) - L (g ε)) k =
      ampTaylorCoeff (fun ε => L (f ε)) k - ampTaylorCoeff (fun ε => L (g ε)) k := by
    exact scalarMoserCoeffSub ((L.analyticAt _).comp (f := f) a) ((L.analyticAt _).comp (f := g) b) k
  rw [subCoeff,eq',sub_self]

/-- One remainder and one spatial Lipschitz bound on the entire real Moser
time interval. Only germs in complex time and chart position are needed at
each time on the marked trajectory. -/
private theorem uniformMoserFieldBounds_on_unitInterval (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (analyticODEField_uniform_remainder : T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_analytic_ode_field_uniform_remainder) (reads : T_6_jet_coeff_trunc_formula)
    (clm : T_6_jet_coeff_clm_comp) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (N : ℕ) (V W : ℂ × (ℂ × P9Pt) → P9Pt) (z : P9Pt)
    (hol : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ V (0,(t:ℂ),z) ∧ AnalyticAt ℂ W (0,(t:ℂ),z))
    (jets : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ q : ℂ × P9Pt in 𝓝 ((t:ℂ),z),
      jetTruncVec N (fun ε => V (ε,q)) = jetTruncVec N (fun ε => W (ε,q))) :
    ∃ (r C : ℝ) (L : NNReal), 0 < r ∧ 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ ε ∈ ball (0:ℂ) r,
      (∀ x ∈ ball z r, ‖V (ε,(t:ℂ),x) - W (ε,(t:ℂ),x)‖ ≤ C * ‖ε‖ ^ (N+1)) ∧
      LipschitzOnWith L (fun x => W (ε,(t:ℂ),x)) (ball z r) := by
  let good := fun (S : Set ℝ) => ∃ (r C : ℝ) (L : NNReal), 0 < r ∧ 0 ≤ C ∧ ∀ t ∈ S, ∀ ε ∈ ball (0:ℂ) r,
      (∀ x ∈ ball z r, ‖V (ε,(t:ℂ),x) - W (ε,(t:ℂ),x)‖ ≤ C * ‖ε‖ ^ (N+1)) ∧
      LipschitzOnWith L (fun x => W (ε,(t:ℂ),x)) (ball z r)
  change good (Icc (0:ℝ) 1)
  refine isCompact_Icc.induction_on (p := good) ⟨1,0,0,zero_lt_one,le_rfl,by simp⟩ ?_ ?_ ?_
  · intro S T subset h
    obtain ⟨r,C,L,hr,hC,ok⟩ := h
    exact ⟨r,C,L,hr,hC,fun t ht => ok t (subset ht)⟩
  · intro S T hS hT
    obtain ⟨a,A,K,ha,hA,ok⟩ := hS
    obtain ⟨b,B,L,hb,hB,ok'⟩ := hT
    refine ⟨min a b,max A B,max K L,lt_min ha hb,hA.trans (le_max_left _ _),?_⟩
    intro t ht ε he
    rcases ht with h | h
    · obtain ⟨bound,lip⟩ := ok t h ε (ball_subset_ball (min_le_left _ _) he)
      exact ⟨fun x hx => (bound x (ball_subset_ball (min_le_left _ _) hx)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        (lip.mono (ball_subset_ball (min_le_left _ _))).weaken (le_max_left _ _)⟩
    · obtain ⟨bound,lip⟩ := ok' t h ε (ball_subset_ball (min_le_right _ _) he)
      exact ⟨fun x hx => (bound x (ball_subset_ball (min_le_right _ _) hx)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        (lip.mono (ball_subset_ball (min_le_right _ _))).weaken (le_max_right _ _)⟩
  · intro t ht
    let q : ℂ × P9Pt := ((t:ℂ),z)
    have ⟨a,b⟩ := hol t ht
    let embed := ContinuousLinearMap.inr ℂ ℂ P9Pt
    let diff := fun u : ℂ × (ℂ × P9Pt) => embed (V u - W u)
    have an : AnalyticAt ℂ diff (0,q) := (embed.analyticAt _).comp (a.sub b)
    have insert : Tendsto (fun v : ℂ × P9Pt => ((0:ℂ),v)) (𝓝 q) (𝓝 (0,q)) :=
      continuousAt_const.prodMk continuousAt_id
    have vanish : ∀ᶠ v in 𝓝 q, ∀ k ≤ N, ampTaylorCoeff (fun ε => diff (ε,v)) k = 0 := by
      filter_upwards [jets t ht,insert.eventually a.eventually_analyticAt,insert.eventually b.eventually_analyticAt]
        with v e av bv
      intro k hk
      have x := analyticAt_amplitude_slice av
      have y := analyticAt_amplitude_slice bv
      exact (clm P9Pt (ℂ × P9Pt) embed _ (x.sub y) k).trans
        ((congrArg embed (vectorAmpDifferenceCoeff reads clm N _ _ x y e k hk)).trans (map_zero embed))
    obtain ⟨r,C,hr,hC,bound⟩ := analyticODEField_uniform_remainder coeff series tail N diff q an vanish
    obtain ⟨L,O,hO,lip⟩ := b.hasStrictFDerivAt.exists_lipschitzOnWith
    obtain ⟨s,hs,within⟩ := Metric.mem_nhds_iff.mp hO
    let m := min r s
    have hm : 0 < m := lt_min hr hs
    let times := {u : ℝ | (u:ℂ) ∈ ball (t:ℂ) m}
    have tm : times ∈ 𝓝 t := Complex.continuous_ofReal.continuousAt (ball_mem_nhds _ hm)
    refine ⟨times,mem_nhdsWithin_of_mem_nhds tm,m,C,L,hm,hC,?_⟩
    intro u hu ε he
    have pair (x : P9Pt) (hx : x ∈ ball z m) : ((u:ℂ),x) ∈ ball q m := by
      change dist ((u:ℂ),x) ((t:ℂ),z) < m
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨hu,hx⟩
    have inO (x : P9Pt) (hx : x ∈ ball z m) : (ε,(u:ℂ),x) ∈ O := by
      apply within
      change dist (ε,((u:ℂ),x)) (0,q) < s
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp he).trans_le (min_le_right _ _),(mem_ball.mp (pair x hx)).trans_le (min_le_right _ _)⟩
    constructor
    · intro x hx
      have e := bound ε (ball_subset_ball (min_le_left _ _) he) ((u:ℂ),x)
        (ball_subset_ball (min_le_left _ _) (pair x hx))
      simpa [diff,embed,Prod.norm_def] using e
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have e := lip.dist_le_mul (ε,(u:ℂ),x) (inO x hx) (ε,(u:ℂ),y) (inO y hy)
      simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using e

/-- From field jets to genuine time-one jets for the analytic families of
initialized paths. The common state domain and the uniform Gronwall constants
come from compactness of the real time interval at the marked trajectory. -/
private theorem realMoserPathEndpointJets (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (analyticODEField_uniform_remainder : T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_analytic_ode_field_uniform_remainder) (ode : T_6_jet_ode_congruent)
    (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (clm : T_6_jet_coeff_clm_comp) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (N : ℕ) (V W : ℂ × (ℂ × P9Pt) → P9Pt) (z : P9Pt)
    (hol : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ V (0,(t:ℂ),z) ∧ AnalyticAt ℂ W (0,(t:ℂ),z))
    (jets : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ q : ℂ × P9Pt in 𝓝 ((t:ℂ),z),
      jetTruncVec N (fun ε => V (ε,q)) = jetTruncVec N (fun ε => W (ε,q)))
    (Φ Ψ : ℂ × P9Pt → C(Icc (0:ℝ) 1,P9Pt)) (clock : ℝ → Icc (0:ℝ) 1)
    (a : AnalyticAt ℂ Φ (0,z)) (b : AnalyticAt ℂ Ψ (0,z))
    (fixed : Φ (0,z) = ContinuousMap.const _ z ∧ Ψ (0,z) = ContinuousMap.const _ z)
    (paths : ∀ᶠ q : ℂ × P9Pt in 𝓝 (0,z), Φ q (clock 0) = q.2 ∧ Ψ q (clock 0) = q.2 ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Φ q (clock s)) (V (q.1,(t:ℂ),Φ q (clock t))) (Icc 0 1) t ∧
        HasDerivWithinAt (fun s => Ψ q (clock s)) (W (q.1,(t:ℂ),Ψ q (clock t))) (Icc 0 1) t) :
    ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (0:ℝ) 1, jetTruncVec N (fun ε => Φ (ε,x) (clock t)) =
      jetTruncVec N (fun ε => Ψ (ε,x) (clock t)) := by
  obtain ⟨r,C,L,hr,hC,estimate⟩ := (uniformMoserFieldBounds_on_unitInterval analyticAt_amplitude_slice analyticODEField_uniform_remainder) reads clm coeff series tail N V W z hol jets
  let center := ContinuousMap.const (Icc (0:ℝ) 1) z
  have nearF : ∀ᶠ q in 𝓝 ((0:ℂ),z), Φ q ∈ ball center r := by
    apply a.continuousAt.preimage_mem_nhds
    rw [fixed.1]
    exact ball_mem_nhds _ hr
  have nearG : ∀ᶠ q in 𝓝 ((0:ℂ),z), Ψ q ∈ ball center r := by
    apply b.continuousAt.preimage_mem_nhds
    rw [fixed.2]
    exact ball_mem_nhds _ hr
  obtain ⟨d,hd,box⟩ := Metric.eventually_nhds_iff.mp
    (a.eventually_analyticAt.and (b.eventually_analyticAt.and (paths.and (nearF.and nearG))))
  filter_upwards [ball_mem_nhds z hd] with x hx
  let m := min d r
  have hm : 0 < m := lt_min hd hr
  have localData (ε : ℂ) (he : ε ∈ ball (0:ℂ) m) := box (y := (ε,x))
    (show dist (ε,x) (0,z) < d by rw [Prod.dist_eq,max_lt_iff]; exact ⟨(mem_ball.mp he).trans_le (min_le_left _ _),hx⟩)
  let f := fun ε s => Φ (ε,x) (clock s)
  let g := fun ε s => Ψ (ε,x) (clock s)
  have an (ε : ℂ) (he : ε ∈ ball (0:ℂ) m) (s : ℝ) : AnalyticAt ℂ (fun e => f e s) ε ∧
      AnalyticAt ℂ (fun e => g e s) ε := by
    let ev : C(Icc (0:ℝ) 1,P9Pt) →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ (clock s)
    have left := (ev.analyticAt (Φ (ε,x))).comp (f := fun e => Φ (e,x))
      (analyticAt_amplitude_slice (localData ε he).1)
    have right := (ev.analyticAt (Ψ (ε,x))).comp (f := fun e => Ψ (e,x))
      (analyticAt_amplitude_slice (localData ε he).2.1)
    exact ⟨left,right⟩
  have equations (ε : ℂ) (he : ε ∈ ball (0:ℂ) m) := (localData ε he).2.2.1
  have result := (ode P9Pt N (fun ε t y => V (ε,(t:ℂ),y)) (fun ε t y => W (ε,(t:ℂ),y))
    f g (ball z r) m 1 C 0 L hm
    (fun ε he t ht => (estimate t ht ε (ball_subset_ball (min_le_right _ _) he)).1)
    (fun ε he t ht => (estimate t ht ε (ball_subset_ball (min_le_right _ _) he)).2)
    (fun ε he => ⟨by simp only [f,g,(equations ε he).1,(equations ε he).2.1,sub_self,norm_zero,zero_mul,le_refl],
      fun t ht => ⟨((equations ε he).2.2 t ht).1,((equations ε he).2.2 t ht).2,
        (ContinuousMap.dist_apply_le_dist (f := Φ (ε,x)) (g := center) (clock t)).trans_lt (localData ε he).2.2.2.1,
        (ContinuousMap.dist_apply_le_dist (f := Ψ (ε,x)) (g := center) (clock t)).trans_lt (localData ε he).2.2.2.2⟩⟩)
    (fun t _ => ⟨fun ε he => (an ε he t).1.differentiableAt.differentiableWithinAt,
      fun ε he => (an ε he t).2.differentiableAt.differentiableWithinAt⟩)).2
  intro t ht
  funext j
  apply (basic N).2.2.2.2.2
  intro k hk
  change jetCoeff N (jetTrunc N (fun ε => f ε t j)) k = jetCoeff N (jetTrunc N (fun ε => g ε t j)) k
  rw [reads,reads,ite_eq_left hk,ite_eq_left hk]
  let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j
  have atZero := an 0 (mem_ball_self hm) t
  have eqn := (clm P9Pt ℂ proj (fun ε => f ε t - g ε t) (atZero.1.sub atZero.2) k).trans
    ((congrArg proj (result t ht k hk)).trans (map_zero proj))
  simp only [map_sub] at eqn
  have af : AnalyticAt ℂ (fun ε => proj (f ε t)) 0 := (proj.analyticAt _).comp atZero.1
  have ag : AnalyticAt ℂ (fun ε => proj (g ε t)) 0 := (proj.analyticAt _).comp atZero.2
  rw [scalarMoserCoeffSub af ag k,sub_eq_zero] at eqn
  exact eqn

/-- The card `T_6_3_real_moser_path_endpoint_jets`. -/
theorem S_6_3_real_moser_path_endpoint_jets_v1
    (card_h1 : T_6_3_analytic_at_amplitude_slice)
    (card_h2 : T_6_3_analytic_ode_field_uniform_remainder)
    (card_h3 : T_6_jet_ode_congruent)
    (card_h4 : T_6_jet_coeff_trunc_formula)
    (card_h5 : T_5_jet_coeff_basic)
    (card_h6 : T_6_jet_coeff_clm_comp)
    (card_h7 : T_6_3_taylor_coeff_bound)
    (card_h8 : T_6_3_taylor_hasSum)
    (card_h9 : T_6_3_geometric_tail) :
    T_6_3_real_moser_path_endpoint_jets := by
  unfold T_6_3_real_moser_path_endpoint_jets
  intro N V W z hol jets Φ Ψ clock a b fixed paths
  exact @realMoserPathEndpointJets card_h1 (fun _ _ _ => card_h2) card_h3 card_h4 card_h5 card_h6 card_h7 card_h8 card_h9 N V W z hol jets Φ Ψ clock a b fixed paths

end ProjectiveTwistorEinsteinGerms.Cards
