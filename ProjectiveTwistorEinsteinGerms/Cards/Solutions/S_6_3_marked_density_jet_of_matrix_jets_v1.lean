module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_density_jet_of_matrix_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_density_iter_reads
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tg_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tg_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter

open scoped Topology

/-- Jets of a constant multiple. -/
private theorem jetTrunc_const_mul (ring : T_6_jet_trunc_ring_hom) (N : ℕ) (c : ℂ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h : jetTrunc N f = jetTrunc N g) :
    jetTrunc N (fun ε => c * f ε) = jetTrunc N (fun ε => c * g ε) := by
  have ef := (ring N (fun _ => c) f analyticAt_const hf).2.1
  have eg := (ring N (fun _ => c) g analyticAt_const hg).2.1
  exact ef.trans (h ▸ eg.symm)

private theorem inverseSide (matInv : T_6_jet_trunc_matrix_inv) (N : ℕ)
    (M : ℂ → Matrix Index Index ℂ) (am : ∀ a b, AnalyticAt ℂ (fun ε => M ε a b) 0)
    (dm : (M 0).det ≠ 0) :
    (∀ a b, AnalyticAt ℂ (fun ε => (M ε)⁻¹ a b) 0) ∧
    (Matrix.of fun i j => jetTrunc N (fun ε => (M ε)⁻¹ ((Fintype.equivFin Index).symm i)
        ((Fintype.equivFin Index).symm j))) =
      (Matrix.of fun i j => jetTrunc N (fun ε => M ε ((Fintype.equivFin Index).symm i)
        ((Fintype.equivFin Index).symm j)))⁻¹ := by
  let e := Fintype.equivFin Index
  have ev : ∀ᶠ ε in 𝓝 (0:ℂ), ∀ a b, AnalyticAt ℂ (fun ε => M ε a b) ε := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact (am a b).eventually_analyticAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp ev
  let F : ℂ × Unit → Matrix (Fin (Fintype.card Index)) (Fin (Fintype.card Index)) ℂ :=
    fun p => (M p.1).submatrix e.symm e.symm
  let V : Set (ℂ × Unit) := Metric.ball (0:ℂ) ρ ×ˢ Set.univ
  have hV : IsOpen V := Metric.isOpen_ball.prod isOpen_univ
  have hA : ∀ i j, AnalyticOnNhd ℂ (fun p => F p i j) V := by
    intro i j p hp
    exact (hball p.1 hp.1 (e.symm i) (e.symm j)).comp (f := fun p : ℂ × Unit => p.1)
      (g := fun ε => M ε (e.symm i) (e.symm j)) analyticAt_fst
  obtain ⟨_, hinv, hjet⟩ := matInv Unit (Fintype.card Index) V F hV hA
  have hdet : (F ((0:ℂ), ())).det ≠ 0 := by
    change ((M 0).submatrix e.symm e.symm).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact dm
  have h0 : ((0:ℂ), ()) ∈ V ∩ {p | (F p).det ≠ 0} :=
    ⟨⟨Metric.mem_ball_self hρ, Set.mem_univ _⟩, hdet⟩
  have entry (ε : ℂ) (a b : Index) : (F (ε, ()))⁻¹ (e a) (e b) = (M ε)⁻¹ a b := by
    change ((M ε).submatrix e.symm e.symm)⁻¹ (e a) (e b) = (M ε)⁻¹ a b
    rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro a b
    have h := (hinv (e a) (e b) _ h0).comp (f := fun ε : ℂ => (ε, ()))
      (g := fun p => (F p)⁻¹ (e a) (e b)) (analyticAt_id.prod analyticAt_const)
    have hf : ((fun p => (F p)⁻¹ (e a) (e b)) ∘ fun ε : ℂ => (ε, ())) =
        fun ε => (M ε)⁻¹ a b := by
      funext ε
      exact entry ε a b
    rw [hf] at h
    exact h
  · obtain ⟨_, _, hB, _⟩ := hjet () h0 N
    have hl : (Matrix.of fun i j => jetTrunc N (fun ε => (M ε)⁻¹ (e.symm i) (e.symm j))) =
        fun i j => jetTrunc N (fun ε => (F (ε, ()))⁻¹ i j) := by
      funext i j
      have hf : (fun ε => (F (ε, ()))⁻¹ i j) = fun ε => (M ε)⁻¹ (e.symm i) (e.symm j) := by
        funext ε
        have := entry ε (e.symm i) (e.symm j)
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      rw [hf]
      rfl
    rw [hl, hB]
    rfl

/-- Two analytic matrix families with invertible value at `ε = 0` and the same amplitude
jets have inverses with analytic entries and the same amplitude jets. -/
private theorem jetInverseEntries (matInv : T_6_jet_trunc_matrix_inv) (N : ℕ)
    (Mf Mc : ℂ → Matrix Index Index ℂ)
    (af : ∀ a b, AnalyticAt ℂ (fun ε => Mf ε a b) 0) (ac : ∀ a b, AnalyticAt ℂ (fun ε => Mc ε a b) 0)
    (df : (Mf 0).det ≠ 0) (dc : (Mc 0).det ≠ 0)
    (same : ∀ a b, jetTrunc N (fun ε => Mf ε a b) = jetTrunc N (fun ε => Mc ε a b)) :
    (∀ a b, AnalyticAt ℂ (fun ε => (Mf ε)⁻¹ a b) 0) ∧
    (∀ a b, AnalyticAt ℂ (fun ε => (Mc ε)⁻¹ a b) 0) ∧
    ∀ a b, jetTrunc N (fun ε => (Mf ε)⁻¹ a b) = jetTrunc N (fun ε => (Mc ε)⁻¹ a b) := by
  obtain ⟨hf, ef⟩ := inverseSide matInv N Mf af df
  obtain ⟨hc, ec⟩ := inverseSide matInv N Mc ac dc
  refine ⟨hf, hc, fun a b => ?_⟩
  have hA : (Matrix.of fun i j => jetTrunc N (fun ε => Mf ε ((Fintype.equivFin Index).symm i)
        ((Fintype.equivFin Index).symm j))) =
      (Matrix.of fun i j => jetTrunc N (fun ε => Mc ε ((Fintype.equivFin Index).symm i)
        ((Fintype.equivFin Index).symm j))) := by
    ext i j
    exact same _ _
  have hB := ef.trans (hA ▸ ec.symm)
  have := congrFun (congrFun hB (Fintype.equivFin Index a)) (Fintype.equivFin Index b)
  simpa only [Matrix.of_apply, Equiv.symm_apply_apply] using this

/-- The squared density read from the fixed trace of the inverse auxiliary metric. -/
private theorem densitySquareOfTrace (σ : ℂ) (M : Matrix Index Index ℂ)
    (hdet : (σ ^ 2 • M).det ≠ 0)
    (htr : (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σ ^ 2 • M)⁻¹) i j) = 4) :
    M.det ≠ 0 ∧ σ ^ 2 = ∑ k : Index × Index, (FixedTangent.metric k.1 k.2 / 4) * (M⁻¹) k.1 k.2 := by
  rw [Matrix.det_smul] at hdet
  have hs : σ ^ 2 ≠ 0 := fun h => hdet (by rw [h, zero_pow Fintype.card_ne_zero, zero_mul])
  have hM : M.det ≠ 0 := fun h => hdet (by rw [h, mul_zero])
  have hinv : (σ ^ 2 • M)⁻¹ = (σ ^ 2)⁻¹ • M⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
      smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [hinv] at htr
  simp only [Matrix.smul_apply, smul_eq_mul] at htr
  have e1 : ∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σ ^ 2)⁻¹ * (M⁻¹) i j) =
      (σ ^ 2)⁻¹ * ∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (M⁻¹) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ k : Index × Index, (FixedTangent.metric k.1 k.2 / 4) * (M⁻¹) k.1 k.2 =
      (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (M⁻¹) i j) / 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1] at htr
  refine ⟨hM, ?_⟩
  rw [e2]
  have h4 : σ ^ 2 * ((σ ^ 2)⁻¹ * ∑ i : Index, ∑ j : Index, FixedTangent.metric i j * (M⁻¹) i j) =
      σ ^ 2 * 4 := by rw [htr]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at h4
  rw [h4]
  ring

/-- Two square roots near `1` of the same number agree. -/
private theorem sqrtNearOne_unique {u v : ℂ} (h : u ^ 2 = v ^ 2) (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    u = v := by
  have h2 : (u - v) * (u + v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exfalso
    have e : (2:ℂ) = -(v - 1) - (u - 1) := by linear_combination h3
    have hn : ‖(2:ℂ)‖ ≤ ‖v - 1‖ + ‖u - 1‖ := by
      calc ‖(2:ℂ)‖ = ‖-(v - 1) - (u - 1)‖ := by rw [← e]
        _ ≤ ‖-(v - 1)‖ + ‖u - 1‖ := norm_sub_le _ _
        _ = ‖v - 1‖ + ‖u - 1‖ := by rw [norm_neg]
    have two : ‖(2:ℂ)‖ = 2 := by simp
    linarith

/-- Group 4, slice form: the density jets from the jets of `M = E^* g_phys` and the
fixed trace of the inverse auxiliary metric `σ² • M`, on both sides. -/
private theorem markedDensityJetOfMatrixJets (markedDensityIter_reads : T_6_3_marked_density_iter_reads) (tgJetTrunc_congr_germ : T_6_3_tg_jet_trunc_congr_germ) (tgJetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_tg_jet_trunc_finset_sum) (ring : T_6_jet_trunc_ring_hom)
    (res : T_6_jet_trunc_residue) (matInv : T_6_jet_trunc_matrix_inv) (N : ℕ)
    (σf σc : ℂ → ℂ) (Mf Mc : ℂ → Matrix Index Index ℂ)
    (sf : AnalyticAt ℂ σf 0) (sc : AnalyticAt ℂ σc 0)
    (af : ∀ a b, AnalyticAt ℂ (fun ε => Mf ε a b) 0) (ac : ∀ a b, AnalyticAt ℂ (fun ε => Mc ε a b) 0)
    (same : ∀ a b, jetTrunc N (fun ε => Mf ε a b) = jetTrunc N (fun ε => Mc ε a b))
    (tf : ∀ᶠ ε in 𝓝 (0:ℂ), (σf ε ^ 2 • Mf ε).det ≠ 0 ∧
      (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σf ε ^ 2 • Mf ε)⁻¹) i j) = 4)
    (tc : ∀ᶠ ε in 𝓝 (0:ℂ), (σc ε ^ 2 • Mc ε).det ≠ 0 ∧
      (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * ((σc ε ^ 2 • Mc ε)⁻¹) i j) = 4)
    (nf : ‖σf 0 - 1‖ < 1) (nc : ‖σc 0 - 1‖ < 1) :
    jetTrunc N σf = jetTrunc N σc := by
  have kf := tf.mono fun ε h => densitySquareOfTrace (σf ε) (Mf ε) h.1 h.2
  have kc := tc.mono fun ε h => densitySquareOfTrace (σc ε) (Mc ε) h.1 h.2
  obtain ⟨if', ic', ji⟩ := jetInverseEntries matInv N Mf Mc af ac kf.self_of_nhds.1
    kc.self_of_nhds.1 same
  let c : Index × Index → ℂ := fun k => FixedTangent.metric k.1 k.2 / 4
  have sqf : (fun ε => σf ε ^ 2) =ᶠ[𝓝 0]
      fun ε => ∑ k ∈ Finset.univ, (fun k ε => c k * (Mf ε)⁻¹ k.1 k.2) k ε :=
    kf.mono fun ε h => h.2
  have sqc : (fun ε => σc ε ^ 2) =ᶠ[𝓝 0]
      fun ε => ∑ k ∈ Finset.univ, (fun k ε => c k * (Mc ε)⁻¹ k.1 k.2) k ε :=
    kc.mono fun ε h => h.2
  have anf : ∀ k ∈ (Finset.univ : Finset (Index × Index)),
      AnalyticAt ℂ ((fun k ε => c k * (Mf ε)⁻¹ k.1 k.2) k) 0 :=
    fun k _ => analyticAt_const.mul (if' k.1 k.2)
  have anc : ∀ k ∈ (Finset.univ : Finset (Index × Index)),
      AnalyticAt ℂ ((fun k ε => c k * (Mc ε)⁻¹ k.1 k.2) k) 0 :=
    fun k _ => analyticAt_const.mul (ic' k.1 k.2)
  have sqj : jetTrunc N (fun ε => σf ε ^ 2) = jetTrunc N (fun ε => σc ε ^ 2) := by
    rw [tgJetTrunc_congr_germ N sqf, tgJetTrunc_congr_germ N sqc,
      tgJetTrunc_finset_sum ring N _ _ anf, tgJetTrunc_finset_sum ring N _ _ anc]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact jetTrunc_const_mul ring N (c k) (if' k.1 k.2) (ic' k.1 k.2) (ji k.1 k.2)
  have sq0 : σf 0 ^ 2 = σc 0 ^ 2 := by
    have h := congrArg (residue N) sqj
    rwa [res N (fun ε => σf ε ^ 2), res N (fun ε => σc ε ^ 2)] at h
  have v0 : σf 0 = σc 0 := sqrtNearOne_unique sq0 nf nc
  have nz (u : ℂ) (hu : ‖u - 1‖ < 1) : u ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hu
    exact lt_irrefl _ hu
  calc jetTrunc N σf = markedDensityIter N (jetTrunc N (fun e => σf e ^ 2)) (σf 0) N :=
        (markedDensityIter_reads N _ σf sf (nz _ nf) rfl).symm
    _ = markedDensityIter N (jetTrunc N (fun e => σc e ^ 2)) (σc 0) N := by rw [sqj, v0]
    _ = jetTrunc N σc := markedDensityIter_reads N _ σc sc (nz _ nc) rfl

/-- The card `T_6_3_marked_density_jet_of_matrix_jets`. -/
theorem S_6_3_marked_density_jet_of_matrix_jets_v1
    (h1 : T_6_3_marked_density_iter_reads)
    (h2 : T_6_3_tg_jet_trunc_congr_germ)
    (h3 : T_6_3_tg_jet_trunc_finset_sum)
    (h4 : T_6_jet_trunc_ring_hom)
    (h5 : T_6_jet_trunc_residue)
    (h6 : T_6_jet_trunc_matrix_inv) :
    T_6_3_marked_density_jet_of_matrix_jets := by
  unfold T_6_3_marked_density_jet_of_matrix_jets
  intro N σf σc Mf Mc sf sc af ac same tf tc nf nc
  exact @markedDensityJetOfMatrixJets h1 h2 (fun _ => h3) h4 h5 h6 N σf σc Mf Mc sf sc af ac same tf tc nf nc

end ProjectiveTwistorEinsteinGerms.Cards
