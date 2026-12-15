module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_metrics_from_restricted_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_source_graph_spatial_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_source_nine_direction_finite_system_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_source_nine_direction_flat_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_finite_nine_readout_regular_at_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_finite_nine_graph_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_raw_metric_from_auxiliary_v1
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

private theorem sourceMarkedSymmetryAtReadoutPoint
    {N : ℕ} {C : GenerationStage N} (R : SourceStageReadout) (x : MPt)
    (hR : IsSourceStageReadout C R) (hx : x ∈ ball (0 : MPt) R.pointRadius)
    (hMark : ∀ᶠ w in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
      R.lift.rawMetric w.1 w.2 a b = R.lift.rawMetric w.1 w.2 b a) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a b : Index,
      R.lift.rawMetric ε x a b = R.lift.rawMetric ε x b a := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  let f := fun w : ℂ × MPt => R.lift.rawMetric w.1 w.2 a b
  let g := fun w : ℂ × MPt => R.lift.rawMetric w.1 w.2 b a
  have hf (y : MPt) (hy : y ∈ ball (0 : MPt) R.pointRadius) : AnalyticAt ℂ f (0,y) :=
    (hR.2.2.2.1 y hy).2 a b
  have hg (y : MPt) (hy : y ∈ ball (0 : MPt) R.pointRadius) : AnalyticAt ℂ g (0,y) :=
    (hR.2.2.2.1 y hy).2 b a
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hf x hx).eventually_analyticAt.and (hg x hx).eventually_analyticAt)
  let A := ({0} : Set ℂ) ×ˢ ball (0 : MPt) R.pointRadius
  let B := ball (0 : ℂ) δ ×ˢ ({x} : Set MPt)
  have hA : IsPreconnected A := isPreconnected_singleton.prod (convex_ball _ _).isPreconnected
  have hB : IsPreconnected B := (convex_ball _ _).isPreconnected.prod isPreconnected_singleton
  have hConn : IsPreconnected (A ∪ B) :=
    IsPreconnected.union (0,x) (show (0,x) ∈ A from ⟨Set.mem_singleton 0, hx⟩)
      (show (0,x) ∈ B from ⟨mem_ball_self hδ, Set.mem_singleton x⟩) hA hB
  have hBoth (w : ℂ × MPt) (hw : w ∈ A ∪ B) : AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w := by
    obtain ⟨ε,y⟩ := w
    rcases hw with h | h
    · have hε : ε = 0 := Set.mem_singleton_iff.mp h.1
      subst ε
      exact ⟨hf y h.2, hg y h.2⟩
    · have hy : y = x := Set.mem_singleton_iff.mp h.2
      subst y
      apply he (ε,x)
      rw [← ball_prod_same]
      exact ⟨h.1, mem_ball_self hδ⟩
  have h₀ : ((0 : ℂ), (0 : MPt)) ∈ A ∪ B :=
    Or.inl ⟨Set.mem_singleton 0, mem_ball_self hR.1⟩
  have hSym := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w hw => (hBoth w hw).1) (fun w hw => (hBoth w hw).2) hConn h₀
    (hMark.mono fun w hw => hw a b)
  have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) δ := ball_mem_nhds (0 : ℂ) hδ
  exact hNear.mono fun ε hε => hSym (show (ε,x) ∈ A ∪ B from Or.inr ⟨hε, Set.mem_singleton x⟩)

/-- Restriction transports the actual higher system to the lower coefficient
ring without changing its equations. -/
private theorem restrictSourceNine (N : ℕ) (v : Fin 9 → Fin 4 → JetAlgebra (N + 1))
    (H g : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)))
    (hS : H.IsSymm) (hT : 2 * (H 0 3 - H 1 2) = 4)
    (hN : ∀ j : Fin 9, dotProduct (v j) (H.mulVec (v j)) = 0) (hI : H * g = 1) :
    let v₀ := fun j c => restriction N (v j c)
    let H₀ : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun r c => restriction N (H r c)
    let g₀ : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun r c => restriction N (g r c)
    H₀.IsSymm ∧ 2 * (H₀ 0 3 - H₀ 1 2) = 4 ∧
      (∀ j, dotProduct (v₀ j) (H₀.mulVec (v₀ j)) = 0) ∧ H₀ * g₀ = 1 := by
  intro v₀ H₀ g₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    exact congrArg (restriction N) (congrFun (congrFun hS.eq a) b)
  · simpa only [map_mul, map_sub, map_ofNat, H₀] using congrArg (restriction N) hT
  · intro j
    simpa only [dotProduct, Matrix.mulVec, map_sum, map_mul, map_zero, v₀, H₀]
      using congrArg (restriction N) (hN j)
  · ext a b
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) =>
      restriction N (M a b)) hI
    change (∑ c : Fin 4, restriction N (H a c) * restriction N (g c b)) = _
    have hEntry : restriction N ((1 : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1))) a b) =
        (1 : Matrix (Fin 4) (Fin 4) (JetAlgebra N)) a b := by
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    have hSum : (∑ c : Fin 4, restriction N (H a c) * restriction N (g c b)) =
        restriction N ((1 : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1))) a b) := by
      simpa only [Matrix.mul_apply, map_sum, map_mul] using he
    exact hSum.trans hEntry

theorem S_9_7_adjacent_source_metrics_from_restricted_graph_v1_v1
    (hDiff : T_9_7_adjacent_source_graph_spatial_jets_v1)
    (hSys : T_9_7_source_nine_direction_finite_system_v1)
    (hFlat : T_9_7_source_nine_direction_flat_residue_v1)
    (hDet : T_5_2_finite_nine_readout_regular_at_mark)
    (hNine : T_5_2_finite_nine_graph_readout)
    (hTrunc : T_6_jet_trunc_truncate)
    (hRaw : T_9_7_adjacent_raw_metric_from_auxiliary_v1) :
    T_9_7_adjacent_source_metrics_from_restricted_graph_v1 := by
  intro k P a E N p R R' U r hFR hp hRestr hDensity x hx
  let C := E.stage N p
  let C' := E.stage (N + 1) p
  let idx : Fin 4 → Index := ![(0,0),(1,0),(0,1),(1,1)]
  let iidx : Index → Fin 4 := fun a => ![![0,2],![1,3]] a.1 a.2
  let v := fun j c => jetTrunc N (fun ε => nineSpinEntries
    (nineGraphCovectors (R.lift.graph ε (false,false)) x j) c)
  let v' := fun j c => jetTrunc (N + 1) (fun ε => nineSpinEntries
    (nineGraphCovectors (R'.lift.graph ε (false,false)) x j) c)
  let H : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun r c =>
    jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ (idx r) (idx c))
  let H' : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) := fun r c =>
    jetTrunc (N + 1) (fun ε => (R'.lift.auxMetric ε x)⁻¹ (idx r) (idx c))
  let g : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun r c =>
    jetTrunc N (fun ε => R.lift.auxMetric ε x (idx r) (idx c))
  let g' : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) := fun r c =>
    jetTrunc (N + 1) (fun ε => R'.lift.auxMetric ε x (idx r) (idx c))
  let K : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun i j => restriction N (H' i j)
  let hg : Matrix (Fin 4) (Fin 4) (JetAlgebra N) := fun i j => restriction N (g' i j)
  have hRead (m : ℕ) : IsSourceStageReadout (E.stage m p) (E.readout m p) :=
    (hFR.1.2 p hp m).1.1.1
  have hAn (m : ℕ) : IsAnalyticSourceReadout (E.stage m p) (E.readout m p) := (hFR.2.1 p hp m).1
  have hSym := sourceMarkedSymmetryAtReadoutPoint R x (hRead N) hx.1 ((hFR.2.2.1 p hp N).1)
  have hSym' := sourceMarkedSymmetryAtReadoutPoint R' x (hRead (N + 1)) hx.2 ((hFR.2.2.1 p hp (N + 1)).1)
  have hc : (nineDirectionSystem (fun j c => residue N (v j c))).det ≠ 0 :=
    hDet v (hFlat P a E N p x hFR hp hx.1)
  have hV : (fun j c => restriction N (v' j c)) = v := by
    funext j c
    let q₀ := nineDirectionGrid (K := ℂ) j
    let q : K5Dir := ![q₀.1,q₀.2]
    have hq : ‖q‖ ≤ 1 := by
      dsimp only [q,q₀]
      fin_cases j <;> simp [nineDirectionGrid, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
    have hr : 1 < r := lt_min (hRead N).2.1 (hRead (N + 1)).2.1
    have h := (hDiff N C C' R R' (hRead N) (hRead (N + 1)) (hAn N) (hAn (N + 1)) hRestr
      x hx (false,false) q (hq.trans_lt hr)).2 (Pi.single (idx c) 1)
    have hslot (z : Index → ℂ) : nineSpinEntries z c = z (idx c) := by fin_cases c <;> rfl
    change restriction N (jetTrunc (N+1) (fun ε =>
      nineSpinEntries (nineGraphCovectors (R'.lift.graph ε (false,false)) x j) c)) =
      jetTrunc N (fun ε => nineSpinEntries (nineGraphCovectors (R.lift.graph ε (false,false)) x j) c)
    simp_rw [hslot]
    rw [hTrunc N (N + 1) (Nat.le_succ N)]
    exact h
  obtain ⟨hHs, hHt, hHn, hHinv⟩ := hSys N C R x (hRead N) (hAn N) hx.1 hSym
  obtain ⟨hHs', hHt', hHn', hHinv'⟩ := hSys (N + 1) C' R' x (hRead (N + 1)) (hAn (N + 1)) hx.2 hSym'
  obtain ⟨hKs, hKt, hKn, hKinv⟩ := restrictSourceNine N v' H' g' hHs' hHt' hHn' hHinv'
  have hKn' : ∀ j, dotProduct (v j) (K.mulVec (v j)) = 0 := by
    intro j
    rw [← hV]
    exact hKn j
  have hUnit : residue N (1 : JetAlgebra N) ≠ 0 := by simp
  have hgh : g = hg :=
    (hNine v hc 1 hUnit H K g hg hHs hKs hHt hKt hHn hKn'
      (by simpa only [one_pow, one_smul] using hHinv)
      (by simpa only [one_pow, one_smul] using hKinv)).2
  have hAux (b c : Index) :
      jetTrunc N (fun ε => R'.lift.auxMetric ε x b c) =
        jetTrunc N (fun ε => R.lift.auxMetric ε x b c) := by
    have hidx (b : Index) : idx (iidx b) = b := by
      obtain ⟨b₁,b₂⟩ := b
      fin_cases b₁ <;> fin_cases b₂ <;> rfl
    have he := congrFun (congrFun hgh.symm (iidx b)) (iidx c)
    simpa only [g, hg, g', hidx, hTrunc N (N + 1) (Nat.le_succ N)] using he
  have hDen : residue N (C.density x) = 1 := (((hFR.2.2.2.2 p hp).2 N).1 x hx.1).1
  exact fun b c => ⟨hAux b c, hRaw N C C' R R' x (hRead N) (hRead (N + 1))
    hx.1 hx.2 hDen (hDensity x) hAux b c⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
