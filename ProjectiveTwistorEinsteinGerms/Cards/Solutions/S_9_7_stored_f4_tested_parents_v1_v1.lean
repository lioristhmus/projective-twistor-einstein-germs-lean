module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_finite_edge_parent_shrinks_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_tested_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

theorem S_9_7_stored_f4_tested_parents_v1_v1
    (hFlat : T_5_flat_charts_cocycle) (hCore : T_9_7_compact_model_chart_core_v1)
    (hShrink : T_9_7_stored_finite_edge_parent_shrinks_v1) : T_9_7_stored_f4_tested_parents_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRT A A₀ tube C₂ C₃ C₄ U Q hU hQ
  have hDiag (i j : K5Chart) : C₂ i j ⊆ C₂ i i := by
    intro z hz
    obtain ⟨hOverlap, hId, _⟩ := hFlat.1 i z
    exact ⟨hz.1, hOverlap, hId.symm ▸ hz.1⟩
  have hSwap (i j : K5Chart) : MapsTo (k5Transition i j) (C₂ i j) (C₂ j i) := by
    intro z hz
    have hBack := hFlat.2.1 i j z hz.2.1
    exact ⟨hz.2.2, hBack.1, hBack.2.symm ▸ hz.1⟩
  have hCross (i j l : K5Chart) : MapsTo (k5Transition i j) (C₃ i j l) (C₂ j l) := by
    intro z hz
    let chart : Fin 2 → K5Chart := ![j, l]
    have hSeed : z ∈ {w : P9Pt | CompactModelSky w ∧ ∀ u : Fin 2, CompactModelSkyOverlap i (chart u) w} := by
      refine ⟨hz.1.1, ?_⟩
      intro u
      fin_cases u
      · exact hz.1
      · exact hz.2
    exact ((hCore.2 (Fin 2) i chart).2 z hSeed 0 1).1
  have hC₃ (i j l : K5Chart) : IsCompact (C₃ i j l) :=
    (hCore.1 i j).inter_right (hCore.1 i l).isClosed
  have hC₄ (i j l m : K5Chart) : IsCompact (C₄ i j l m) :=
    (hCore.1 i j).inter_right ((hCore.1 i l).isClosed.inter (hCore.1 i m).isClosed)
  let shrink := hShrink P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRT
  let X₂ := K5Chart × K5Chart
  let X₃ := K5Chart × K5Chart × K5Chart
  let X₄ := K5Chart × K5Chart × K5Chart × K5Chart
  have hPseed (e : X₂) :
      IsCompact (C₂ e.1 e.2) ∧ C₂ e.1 e.2 ⊆ C₂ e.1 e.2 ∧
      IsOpen (U e.1 ∩ Q e.1 e.2) ∧ C₂ e.1 e.2 ⊆ U e.1 ∩ Q e.1 e.2 ∧
      IsOpen (U e.2 ∩ Q e.2 e.1) ∧ MapsTo (k5Transition e.1 e.2) (C₂ e.1 e.2) (U e.2 ∩ Q e.2 e.1) := by
    refine ⟨hCore.1 e.1 e.2, Subset.rfl, (hU e.1).1.inter (hQ e.1 e.2).1,
      fun _ hz => ⟨(hU e.1).2 (hDiag e.1 e.2 hz), (hQ e.1 e.2).2 hz⟩,
      (hU e.2).1.inter (hQ e.2 e.1).1, ?_⟩
    intro z hz
    have hx := hSwap e.1 e.2 hz
    exact ⟨(hU e.2).2 (hDiag e.2 e.1 hx), (hQ e.2 e.1).2 hx⟩
  obtain ⟨Ω₁, G₁, hΩ₁, hRet₁, hΩB, hOne⟩ :=
    shrink X₂ Prod.fst Prod.snd (fun e => C₂ e.1 e.2) (fun e => U e.1 ∩ Q e.1 e.2)
      (fun e => U e.2 ∩ Q e.2 e.1) hPseed
  let O_par := fun i j : K5Chart => G₁ (i, j)
  have hOne' (i j : K5Chart) := hOne (i, j)
  obtain ⟨Ω₂, G₂, hΩ₂, hRet₂, _, hTwo⟩ :=
    shrink X₂ Prod.fst Prod.snd (fun e => C₂ e.1 e.2) (fun e => O_par e.1 e.2)
      (fun e => O_par e.2 e.1 ∩ Q e.2 e.1) (fun e =>
        ⟨hCore.1 e.1 e.2, Subset.rfl, (hOne' e.1 e.2).1, (hOne' e.1 e.2).2.1,
          (hOne' e.2 e.1).1.inter (hQ e.2 e.1).1, fun _ hz =>
            ⟨(hOne' e.2 e.1).2.1 (hSwap e.1 e.2 hz), (hQ e.2 e.1).2 (hSwap e.1 e.2 hz)⟩⟩)
  let O := fun i j : K5Chart => G₂ (i, j)
  have hTwo' (i j : K5Chart) := hTwo (i, j)
  obtain ⟨Ω₃, G₃, hΩ₃, hRet₃, _, hThree⟩ :=
    shrink X₃ Prod.fst (fun e => e.2.1) (fun e => C₃ e.1 e.2.1 e.2.2)
      (fun e => O_par e.1 e.2.1 ∩ O_par e.1 e.2.2) (fun e => O e.2.1 e.2.2 ∩ Q e.2.1 e.1)
      (fun ⟨i,j,l⟩ =>
        ⟨hC₃ i j l, inter_subset_left,
          (hOne' i j).1.inter (hOne' i l).1,
          fun _ hz => ⟨(hOne' i j).2.1 hz.1, (hOne' i l).2.1 hz.2⟩,
          (hTwo' j l).1.inter (hQ j i).1,
          fun _ hz => ⟨(hTwo' j l).2.1 (hCross i j l hz), (hQ j i).2 (hSwap i j hz.1)⟩⟩)
  let O3_par := fun i j l : K5Chart => G₃ (i, j, l)
  have hThree' (i j l : K5Chart) := hThree (i, j, l)
  obtain ⟨Ω₄, G₄, hΩ₄, hRet₄, _, hFour⟩ :=
    shrink X₃ Prod.fst (fun e => e.2.1) (fun e => C₃ e.1 e.2.1 e.2.2)
      (fun e => O3_par e.1 e.2.1 e.2.2 ∩ (O e.1 e.2.1 ∩ O e.1 e.2.2))
      (fun e => O3_par e.2.1 e.2.2 e.1 ∩ Q e.2.1 e.1)
      (fun ⟨i,j,l⟩ =>
        ⟨hC₃ i j l, inter_subset_left,
          (hThree' i j l).1.inter ((hTwo' i j).1.inter (hTwo' i l).1),
          fun _ hz => ⟨(hThree' i j l).2.1 hz, (hTwo' i j).2.1 hz.1, (hTwo' i l).2.1 hz.2⟩,
          (hThree' j l i).1.inter (hQ j i).1,
          fun _ hz => ⟨(hThree' j l i).2.1 ⟨hCross i j l hz, hSwap i j hz.1⟩,
            (hQ j i).2 (hSwap i j hz.1)⟩⟩)
  let O3 := fun i j l : K5Chart => G₄ (i, j, l)
  have hFour' (i j l : K5Chart) := hFour (i, j, l)
  obtain ⟨Ω₅, G₅, hΩ₅, hRet₅, _, hFive⟩ :=
    shrink X₄ Prod.fst (fun e => e.2.1) (fun e => C₄ e.1 e.2.1 e.2.2.1 e.2.2.2)
      (fun e => O3 e.1 e.2.1 e.2.2.1 ∩ (O3 e.1 e.2.2.1 e.2.2.2 ∩ O3 e.1 e.2.1 e.2.2.2))
      (fun e => O3 e.2.1 e.2.2.1 e.2.2.2 ∩ Q e.2.1 e.1)
      (fun ⟨i,j,l,m⟩ =>
        ⟨hC₄ i j l m, inter_subset_left,
          (hFour' i j l).1.inter ((hFour' i l m).1.inter (hFour' i j m).1),
          fun _ hz => ⟨(hFour' i j l).2.1 ⟨hz.1, hz.2.1⟩, (hFour' i l m).2.1 hz.2,
            (hFour' i j m).2.1 ⟨hz.1, hz.2.2⟩⟩,
          (hFour' j l m).1.inter (hQ j i).1,
          fun _ hz => ⟨(hFour' j l m).2.1 ⟨hCross i j l ⟨hz.1, hz.2.1⟩,
            hCross i j m ⟨hz.1, hz.2.2⟩⟩, (hQ j i).2 (hSwap i j hz.1)⟩⟩)
  let Ω := Ω₁ ∩ (Ω₂ ∩ (Ω₃ ∩ (Ω₄ ∩ Ω₅)))
  refine ⟨Ω, O_par, O, O3_par, O3, (fun i j l m => G₅ (i, j, l, m)),
    hΩ₁.inter (hΩ₂.inter (hΩ₃.inter (hΩ₄.inter hΩ₅))),
    fun _ hp => ⟨hRet₁ hp, hRet₂ hp, hRet₃ hp, hRet₄ hp, hRet₅ hp⟩,
    inter_subset_left.trans hΩB, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨hO, hCore', hSub, hZero, hImage⟩ := hOne' i j
    exact ⟨hO, hCore', hSub.trans inter_subset_left, hSub.trans inter_subset_right,
      fun p hp => hZero p hp.1,
      fun p hp t ht q hq => ⟨(hImage p hp.1 t ht q hq).1, (hImage p hp.1 t ht q hq).2.1⟩⟩
  · intro i j
    obtain ⟨hO, hCore', hSub, hZero, hImage⟩ := hTwo' i j
    exact ⟨hO, hCore', hSub, fun p hp => hZero p hp.2.1,
      fun p hp t ht q hq => ⟨(hImage p hp.2.1 t ht q hq).1, (hImage p hp.2.1 t ht q hq).2.1⟩⟩
  · intro i j l
    obtain ⟨hO, hCore', hSub, hZero, hImage⟩ := hThree' i j l
    exact ⟨hO, hCore', hSub.trans inter_subset_left, hSub.trans inter_subset_right,
      fun p hp => hZero p hp.2.2.1,
      fun p hp t ht q hq => ⟨(hImage p hp.2.2.1 t ht q hq).1, (hImage p hp.2.2.1 t ht q hq).2.1⟩⟩
  · intro i j l
    obtain ⟨hO, hCore', hSub, hZero, hImage⟩ := hFour' i j l
    exact ⟨hO, hCore', hSub.trans inter_subset_left, fun _ hz => (hSub hz).2.1,
      fun _ hz => (hSub hz).2.2, fun p hp => hZero p hp.2.2.2.1,
      fun p hp t ht q hq => ⟨(hImage p hp.2.2.2.1 t ht q hq).1, (hImage p hp.2.2.2.1 t ht q hq).2.1⟩⟩
  · intro i j l m
    obtain ⟨hO, hCore', hSub, hZero, hImage⟩ := hFive (i, j, l, m)
    exact ⟨hO, hCore', hSub.trans inter_subset_left, fun _ hz => (hSub hz).2.1,
      fun _ hz => (hSub hz).2.2, fun p hp => hZero p hp.2.2.2.2,
      fun p hp t ht q hq => ⟨(hImage p hp.2.2.2.2 t ht q hq).1, (hImage p hp.2.2.2.2 t ht q hq).2.1⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
