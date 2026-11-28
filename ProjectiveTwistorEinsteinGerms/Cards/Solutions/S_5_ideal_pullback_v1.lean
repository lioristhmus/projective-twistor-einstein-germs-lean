module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Analytic.Constructions

/-!
Strategy: induction on `n`, for all open `U`, `U'` at once. Near `Ψ x`, `k = Σ_{i∈S'} y_i f_i`
with `f_i` in the `n`-th power; on `W = U ∩ Ψ⁻¹ W'`, `k ∘ Ψ = Σ Ψ_i · (f_i ∘ Ψ)`, where
`Ψ_i ∈ I¹` and `f_i ∘ Ψ ∈ Iⁿ` by induction; products and finite sums stay in the ideal
(`T_5_ideal_calculus`), and membership is local.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_ideal_pullback_v1.gen_succ {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (n : ℕ) (h : (Fin d → ℂ) → ℂ) : h ∈ k5GenIdeal S U (n + 1) ↔
      ∃ f : Fin d → (Fin d → ℂ) → ℂ, (∀ i ∈ S, f i ∈ k5GenIdeal S U n) ∧
        Set.EqOn h (fun x => ∑ i ∈ S, x i * f i x) U := Iff.rfl

theorem S_5_ideal_pullback_v1.loc_iff {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (n : ℕ) (h : (Fin d → ℂ) → ℂ) : h ∈ k5LocIdeal S U n ↔
      ∀ x ∈ U, ∃ W : Set (Fin d → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ h ∈ k5GenIdeal S W n :=
  Iff.rfl

theorem S_5_ideal_pullback_v1.gen_zero_fun {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) :
    ∀ n : ℕ, (fun _ : Fin d → ℂ => (0 : ℂ)) ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero => exact (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Fin d → ℂ => (0 : ℂ)) U)
  | succ n ih =>
    refine (S_5_ideal_pullback_v1.gen_succ S U n _).2 ⟨fun _ _ => 0, fun _ _ => ih, ?_⟩
    intro x _
    simp

theorem S_5_ideal_pullback_v1.loc_sum (hc : T_5_ideal_calculus) {d : ℕ} (S : Finset (Fin d))
    (U : Set (Fin d → ℂ)) (hU : IsOpen U) (n : ℕ) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (g : ι → (Fin d → ℂ) → ℂ) (hg : ∀ i ∈ s, g i ∈ k5LocIdeal S U n) :
    (fun x => ∑ i ∈ s, g i x) ∈ k5LocIdeal S U n := by
  unfold T_5_ideal_calculus at hc
  obtain ⟨-, -, cadd, -, -, -, -, -, -, -, -, -⟩ := hc d S U hU
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (S_5_ideal_pullback_v1.loc_iff S U n _).2
      (fun _ hx => ⟨U, hU, hx, subset_rfl, S_5_ideal_pullback_v1.gen_zero_fun S U n⟩)
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, g i x) = g a + (fun x => ∑ i ∈ s, g i x) := by
      funext x
      simp [Finset.sum_insert ha]
    rw [e]
    exact (cadd _ _ _ (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))).1

theorem S_5_ideal_pullback_v1 (hc : T_5_ideal_calculus) : T_5_ideal_pullback := by
  unfold T_5_ideal_pullback
  have hc' := hc
  unfold T_5_ideal_calculus at hc'
  intro d e S S' U U' Ψ hU hU' hmap hΨ hgen n
  induction n generalizing U U' with
  | zero =>
    intro k hk
    have hka : AnalyticOnNhd ℂ k U' := ((hc' e S' U' hU').1 k).1 hk
    refine ((hc' d S U hU).1 _).2 (fun x hx => ?_)
    exact (hka (Ψ x) (hmap hx)).comp (hΨ x hx)
  | succ n ih =>
    intro k hk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, cres, cglue⟩ := hc' d S U hU
    refine cglue (n + 1) _ (fun x hx => ?_)
    obtain ⟨W', hW', hxW', -, hkW'⟩ :=
      (S_5_ideal_pullback_v1.loc_iff S' U' (n + 1) k).1 hk (Ψ x) (hmap hx)
    obtain ⟨f, hf, he⟩ := (S_5_ideal_pullback_v1.gen_succ S' W' n k).1 hkW'
    have hW : IsOpen (U ∩ Ψ ⁻¹' W') := hΨ.continuousOn.isOpen_inter_preimage hU hW'
    have hWU : U ∩ Ψ ⁻¹' W' ⊆ U := Set.inter_subset_left
    have hmapW : Set.MapsTo Ψ (U ∩ Ψ ⁻¹' W') W' := fun y hy => hy.2
    obtain ⟨-, -, -, cmulW, -, -, -, -, -, ccongrW, -, -⟩ := hc' d S _ hW
    have hgenW : ∀ i ∈ S', (fun y => Ψ y i) ∈ k5LocIdeal S (U ∩ Ψ ⁻¹' W') 1 :=
      fun i hi => cres 1 _ _ hW hWU (hgen i hi)
    have hfW' : ∀ i ∈ S', f i ∈ k5LocIdeal S' W' n := fun i hi =>
      (S_5_ideal_pullback_v1.loc_iff S' W' n (f i)).2
        (fun _ hy => ⟨W', hW', hy, subset_rfl, hf i hi⟩)
    have hterm : ∀ i ∈ S', (fun y => Ψ y i * f i (Ψ y)) ∈
        k5LocIdeal S (U ∩ Ψ ⁻¹' W') (n + 1) := by
      intro i hi
      have hcomp := ih (U ∩ Ψ ⁻¹' W') W' hW hW' hmapW (hΨ.mono hWU) hgenW (f i) (hfW' i hi)
      have := cmulW 1 n _ _ (hgenW i hi) hcomp
      rw [show 1 + n = n + 1 by omega] at this
      exact this
    have hsum := S_5_ideal_pullback_v1.loc_sum hc S _ hW (n + 1) S'
      (fun i y => Ψ y i * f i (Ψ y)) hterm
    refine ⟨U ∩ Ψ ⁻¹' W', hW, ⟨hx, hxW'⟩, hWU, ?_⟩
    exact ccongrW (n + 1) _ _ hsum (fun y hy => (he hy.2).symm)

end ProjectiveTwistorEinsteinGerms.Cards
