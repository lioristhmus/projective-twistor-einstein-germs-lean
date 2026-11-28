module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_regularity_gen_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_2_an49_regularity` (Section 6.2, Supplier #12)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology

private theorem an49r_componentAmplitude {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {base : Set (GenerationParam k)} {Tc : ℝ} {S : Set X} {Yc : GenerationParam k → ℂ → X → ℂ}
    (h : componentAnalyticOn base Tc S Yc) :
    ∀ p ∈ base, ∀ x ∈ S, DifferentiableOn ℂ (fun ε => Yc p ε x) (ball 0 Tc) ∧
      ContinuousOn (fun ε => Yc p ε x) (closedBall 0 Tc) := by
  intro p hp x hx
  have atε (ε : ℂ) (hε : ε ∈ closedBall (0 : ℂ) Tc) : AnalyticAt ℂ (fun ε => Yc p ε x) ε :=
    (h (p, ε, x) ⟨hp, hε, hx⟩).comp (f := fun ε : ℂ => (p, ε, x))
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  exact ⟨fun ε hε => (atε ε (ball_subset_closedBall hε)).differentiableAt.differentiableWithinAt,
    fun ε hε => (atε ε hε).continuousAt.continuousWithinAt⟩

private theorem an49r_storedAmplitude {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (s : StoredRayComponent) (h : StoredRayAnalyticOn base Tc D Y s) :
    ∀ p ∈ base, ∀ x, x ∈ D.parent s →
      DifferentiableOn ℂ (fun ε => Y p ε s x) (ball 0 Tc) ∧
      ContinuousOn (fun ε => Y p ε s x) (closedBall 0 Tc) := by
  cases s <;> first
    | exact an49r_componentAmplitude (X := P9Pt) h
    | exact an49r_componentAmplitude (X := MPt × K5Dir) h
    | exact an49r_componentAmplitude (X := MPt) h
    | exact an49r_componentAmplitude (X := P9Pt × ℂ) h

private theorem an49r_analytic_mono {k : ℕ} {base : Set (GenerationParam k)}
    {Tc δ Rd r rg a δ₁ R₁ η m m' : ℝ} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (hmm : m ≤ m') (s : StoredRayComponent)
    (h : StoredRayAnalyticOn base Tc (an11Domains δ Rd r rg a δ₁ R₁ η m') Y s) :
    StoredRayAnalyticOn base Tc (an11Domains δ Rd r rg a δ₁ R₁ η m) Y s := by
  have sub : (an11Domains δ Rd r rg a δ₁ R₁ η m).parent s ⊆
      (an11Domains δ Rd r rg a δ₁ R₁ η m').parent s :=
    thickening_mono hmm _
  cases s <;> exact AnalyticOnNhd.mono h (prod_mono subset_rfl (prod_mono subset_rfl sub))

private theorem an49r_boundedOfCoord {n : ℕ} {S : Set (Fin n → ℂ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, ∀ b, ‖x b‖ ≤ c) : Bornology.IsBounded S :=
  (isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := c)).subset fun x hx =>
    mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hc).mpr (h x hx))

private theorem an49r_k5Tube_isBounded (δ R : ℝ) : Bornology.IsBounded (k5Tube δ R) := by
  refine an49r_boundedOfCoord (c := |δ| + |R|) (add_nonneg (abs_nonneg δ) (abs_nonneg R)) ?_
  rintro x ⟨h0, h1, h3, h2, h4⟩ b
  have hδ : δ ≤ |δ| + |R| := (le_abs_self δ).trans (le_add_of_nonneg_right (abs_nonneg R))
  have hR : R ≤ |δ| + |R| := (le_abs_self R).trans (le_add_of_nonneg_left (abs_nonneg δ))
  fin_cases b
  · exact h0.le.trans hδ
  · exact h1.le.trans hδ
  · exact h2.le.trans hR
  · exact h3.le.trans hδ
  · exact h4.le.trans hR

private theorem an49r_physicalTube_isBounded (δ R : ℝ) :
    Bornology.IsBounded (launchPhysicalTube δ R) := by
  refine an49r_boundedOfCoord (c := |δ| + |R|) (add_nonneg (abs_nonneg δ) (abs_nonneg R)) ?_
  rintro x ⟨h0, h1, h2, h3, h4⟩ b
  have hδ : δ ≤ |δ| + |R| := (le_abs_self δ).trans (le_add_of_nonneg_right (abs_nonneg R))
  have hR : R ≤ |δ| + |R| := (le_abs_self R).trans (le_add_of_nonneg_left (abs_nonneg δ))
  fin_cases b
  · exact h0.le.trans hδ
  · exact h1.le.trans hδ
  · exact h2.le.trans hδ
  · exact h3.le.trans hR
  · exact h4.le.trans hR

private theorem an49r_an11DomainCore_isBounded (δ Rd r rg a δ₁ R₁ η : ℝ) (s : StoredRayComponent) :
    Bornology.IsBounded (an11DomainCore δ Rd r rg a δ₁ R₁ η s) := by
  cases s with
  | moser i inv q =>
    cases inv
    · exact an49r_k5Tube_isBounded δ Rd
    · exact an49r_physicalTube_isBounded δ₁ R₁
  | moserMultiplier _ _ => exact an49r_k5Tube_isBounded δ Rd
  | cauchy _ _ => exact an49r_k5Tube_isBounded δ Rd
  | contact _ _ _ => exact (an49r_k5Tube_isBounded δ Rd).subset fun x hx => hx.1
  | multiplier _ _ _ => exact (an49r_k5Tube_isBounded δ Rd).subset fun x hx => hx.1
  | hit _ _ _ => exact (an49r_k5Tube_isBounded δ Rd).subset fun x hx => hx.1
  | hitTime _ _ => exact (an49r_k5Tube_isBounded δ Rd).subset fun x hx => hx.1
  | optical _ _ _ _ _ => exact (an49r_k5Tube_isBounded δ Rd).subset fun x hx => hx.1
  | graph _ => exact isBounded_ball.prod isBounded_ball
  | graphBeforeEvaluation _ => exact isBounded_ball.prod isBounded_ball
  | graphDirectionInverse _ _ => exact isBounded_ball.prod isBounded_ball
  | evaluation _ _ => exact isBounded_ball
  | density _ => exact isBounded_ball
  | affine _ _ _ =>
    exact ((an49r_k5Tube_isBounded δ Rd).subset fun x hx => hx.1).prod isBounded_ball

private theorem an49r_componentBound {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [ProperSpace X] {base K : Set (GenerationParam k)} {Tc m m' : ℝ} {core : Set X}
    {Yc : GenerationParam k → ℂ → X → ℂ}
    (h : componentAnalyticOn base Tc (thickening m' core) Yc) (cK : IsCompact K) (hK : K ⊆ base)
    (bdd : Bornology.IsBounded core) (hm : 0 ≤ m) (hmm : m < m') :
    ∃ L, ∀ p ∈ K, ∀ x ∈ thickening m core, ∀ ε : ℂ, ‖ε‖ = Tc → ‖Yc p ε x‖ ≤ L := by
  have cL : IsCompact (cthickening m core) := by
    rw [← cthickening_closure]
    exact bdd.isCompact_closure.cthickening
  have sub : cthickening m core ⊆ thickening m' core :=
    cthickening_subset_thickening' (hm.trans_lt hmm) hmm core
  have cS : IsCompact (K ×ˢ (sphere (0 : ℂ) Tc ×ˢ cthickening m core)) :=
    cK.prod ((isCompact_sphere 0 Tc).prod cL)
  have cont : ContinuousOn (fun v : GenerationParam k × ℂ × X => Yc v.1 v.2.1 v.2.2)
      (K ×ˢ (sphere (0 : ℂ) Tc ×ˢ cthickening m core)) := fun v hv =>
    (h v ⟨hK hv.1, sphere_subset_closedBall hv.2.1, sub hv.2.2⟩).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := cS.exists_bound_of_continuousOn cont
  exact ⟨L, fun p hp x hx ε hε => hL (p, ε, x)
    ⟨hp, mem_sphere_zero_iff_norm.mpr hε, thickening_subset_cthickening m core hx⟩⟩

private theorem an49r_storedBound {k : ℕ} {base K : Set (GenerationParam k)}
    {Tc δ Rd r rg a δ₁ R₁ η m m' : ℝ} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (cK : IsCompact K) (hK : K ⊆ base) (hm : 0 ≤ m) (hmm : m < m') (s : StoredRayComponent)
    (h : StoredRayAnalyticOn base Tc (an11Domains δ Rd r rg a δ₁ R₁ η m') Y s) :
    ∃ L, ∀ p ∈ K, ∀ x, x ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent s →
      ∀ ε : ℂ, ‖ε‖ = Tc → ‖Y p ε s x‖ ≤ L := by
  cases s <;> first
    | exact an49r_componentBound (X := P9Pt) h cK hK
        (an49r_an11DomainCore_isBounded δ Rd r rg a δ₁ R₁ η _) hm hmm
    | exact an49r_componentBound (X := MPt × K5Dir) h cK hK
        (an49r_an11DomainCore_isBounded δ Rd r rg a δ₁ R₁ η _) hm hmm
    | exact an49r_componentBound (X := MPt) h cK hK
        (an49r_an11DomainCore_isBounded δ Rd r rg a δ₁ R₁ η _) hm hmm
    | exact an49r_componentBound (X := P9Pt × ℂ) h cK hK
        (an49r_an11DomainCore_isBounded δ Rd r rg a δ₁ R₁ η _) hm hmm

private abbrev AN49RCode : Type :=
  (K5Chart × Bool × Fin 5) ⊕ (K5Chart × Bool) ⊕ (K5Chart × K5Chart × Fin 5) ⊕
  (K5Chart × K5Chart × Bool) ⊕ K5Chart ⊕ K5Chart ⊕ (K5Chart × Fin 2) ⊕
  (Bool × FixedTangent.Index) ⊕ Bool ⊕ (K5Chart × Fin 2) ⊕ (K5Chart × K5Chart × Fin 5) ⊕
  (K5Chart × K5Chart) ⊕ (K5Chart × K5Chart × Bool × Fin 2 × Fin 2) ⊕ (K5Chart × K5Chart × Fin 6)

private theorem an49r_finite : Finite StoredRayComponent := by
  refine Finite.of_surjective (α := AN49RCode)
    (Sum.elim (fun t : K5Chart × Bool × Fin 5 => StoredRayComponent.moser t.1 t.2.1 t.2.2)
      (Sum.elim (fun t : K5Chart × Bool => StoredRayComponent.moserMultiplier t.1 t.2)
      (Sum.elim (fun t : K5Chart × K5Chart × Fin 5 => StoredRayComponent.contact t.1 t.2.1 t.2.2)
      (Sum.elim (fun t : K5Chart × K5Chart × Bool =>
        StoredRayComponent.multiplier t.1 t.2.1 t.2.2)
      (Sum.elim (fun t : K5Chart => StoredRayComponent.graph t)
      (Sum.elim (fun t : K5Chart => StoredRayComponent.graphBeforeEvaluation t)
      (Sum.elim (fun t : K5Chart × Fin 2 => StoredRayComponent.graphDirectionInverse t.1 t.2)
      (Sum.elim (fun t : Bool × FixedTangent.Index => StoredRayComponent.evaluation t.1 t.2)
      (Sum.elim (fun t : Bool => StoredRayComponent.density t)
      (Sum.elim (fun t : K5Chart × Fin 2 => StoredRayComponent.cauchy t.1 t.2)
      (Sum.elim (fun t : K5Chart × K5Chart × Fin 5 => StoredRayComponent.hit t.1 t.2.1 t.2.2)
      (Sum.elim (fun t : K5Chart × K5Chart => StoredRayComponent.hitTime t.1 t.2)
      (Sum.elim (fun t : K5Chart × K5Chart × Bool × Fin 2 × Fin 2 =>
        StoredRayComponent.optical t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun t : K5Chart × K5Chart × Fin 6 =>
        StoredRayComponent.affine t.1 t.2.1 t.2.2)))))))))))))) ?_
  intro s
  cases s with
  | moser i inv q => exact ⟨.inl (i, inv, q), rfl⟩
  | moserMultiplier i inv => exact ⟨.inr (.inl (i, inv)), rfl⟩
  | contact i j q => exact ⟨.inr (.inr (.inl (i, j, q))), rfl⟩
  | multiplier i j inv => exact ⟨.inr (.inr (.inr (.inl (i, j, inv)))), rfl⟩
  | graph i => exact ⟨.inr (.inr (.inr (.inr (.inl i)))), rfl⟩
  | graphBeforeEvaluation i => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl i))))), rfl⟩
  | graphDirectionInverse i q =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, q))))))), rfl⟩
  | evaluation inv q =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inv, q)))))))), rfl⟩
  | density inv =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inv)))))))), rfl⟩
  | cauchy i q =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, q)))))))))), rfl⟩
  | hit i j q =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j, q))))))))))),
      rfl⟩
  | hitTime i j =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (i, j)))))))))))), rfl⟩
  | optical i j inv b c =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (i, j, inv, b, c))))))))))))), rfl⟩
  | affine i j q =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (i, j, q))))))))))))), rfl⟩

private theorem an49r_allBound {k : ℕ} {base K : Set (GenerationParam k)}
    {Tc δ Rd r rg a δ₁ R₁ η m m' : ℝ} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (cK : IsCompact K) (hK : K ⊆ base) (hm : 0 ≤ m) (hmm : m < m')
    (h : ∀ s, StoredRayAnalyticOn base Tc (an11Domains δ Rd r rg a δ₁ R₁ η m') Y s) :
    ∃ L, ∀ s, ∀ p ∈ K, ∀ x, x ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent s →
      ∀ ε : ℂ, ‖ε‖ = Tc → ‖Y p ε s x‖ ≤ L := by
  have := an49r_finite
  have : Nonempty StoredRayComponent := ⟨.density false⟩
  have hex : ∀ s : StoredRayComponent, ∃ L : ℝ, ∀ p ∈ K, ∀ x,
      x ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent s →
      ∀ ε : ℂ, ‖ε‖ = Tc → ‖Y p ε s x‖ ≤ L :=
    fun s => an49r_storedBound cK hK hm hmm s (h s)
  choose L hL using hex
  obtain ⟨s₀, hs₀⟩ := Finite.exists_max L
  exact ⟨L s₀, fun s p hp x hx ε hε => (hL s p hp x hx ε hε).trans (hs₀ s)⟩

private theorem an49r_reassoc {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (v : GenerationParam k × ℂ × X) :
    AnalyticAt ℂ (fun v : GenerationParam k × ℂ × X => ((v.1, v.2.1), v.2.2)) v :=
  (analyticAt_fst.prod (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd)).prod
    (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)

private theorem an49r_thickening_ball {r r' m : ℝ} (h : r' + m ≤ r) {x : MPt}
    (hx : x ∈ thickening m (ball (0 : MPt) r')) : x ∈ ball (0 : MPt) r := by
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
  rw [mem_ball_zero_iff] at hz ⊢
  rw [dist_eq_norm] at hxz
  have := norm_sub_norm_le x z
  linarith

private theorem an49r_evaluation_analytic {k : ℕ} {N : Set (GenerationParam k)}
    {Y : GenerationParam k → ℂ → StoredRayTuple ℂ} {Tc δ Rd r rg aff δ₁ R₁ η r' m : ℝ}
    (hrr : r' + m ≤ r)
    (hEv : ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) r,
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Y w.1.1 w.1.2) true w.2)
        ((p, ε), y) ∧
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Y w.1.1 w.1.2) false w.2)
        ((p, ε), y) ∧
      storedEval (Y p ε) false (storedEval (Y p ε) true y) = y)
    (inv : Bool) (q : FixedTangent.Index) :
    StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m) Y (.evaluation inv q) := by
  intro v hv
  obtain ⟨hp, hε, hx⟩ := hv
  have hev := hEv v.1 hp v.2.1 hε v.2.2 (an49r_thickening_ball hrr hx)
  cases inv
  · exact analyticAt_pi_iff.mp
      (hev.2.1.comp (f := fun v : GenerationParam k × ℂ × MPt => ((v.1, v.2.1), v.2.2))
        (an49r_reassoc v)) q
  · exact analyticAt_pi_iff.mp
      (hev.1.comp (f := fun v : GenerationParam k × ℂ × MPt => ((v.1, v.2.1), v.2.2))
        (an49r_reassoc v)) q

private theorem an49r_density_analytic {k : ℕ} {N : Set (GenerationParam k)}
    {Y : GenerationParam k → ℂ → StoredRayTuple ℂ} {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    {Tc δ Rd r rg aff δ₁ R₁ η r' m : ℝ} (hrr : r' + m ≤ r)
    (hY : ∀ (p : GenerationParam k) (ε : ℂ) (x : MPt),
      Y p ε (.density false) x = dens ((p, ε), x) ∧
      Y p ε (.density true) x = (dens ((p, ε), x))⁻¹)
    (han : AnalyticOnNhd ℂ dens
      ((N ×ˢ Metric.closedBall (0 : ℂ) Tc) ×ˢ Metric.ball (0 : MPt) r))
    (hne : ∀ q x, dens (q, x) ≠ 0) (inv : Bool) :
    StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m) Y (.density inv) := by
  intro v hv
  obtain ⟨hp, hε, hx⟩ := hv
  have hd : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => dens ((v.1, v.2.1), v.2.2)) v :=
    (han ((v.1, v.2.1), v.2.2) ⟨⟨hp, hε⟩, an49r_thickening_ball hrr hx⟩).comp
      (f := fun v : GenerationParam k × ℂ × MPt => ((v.1, v.2.1), v.2.2)) (an49r_reassoc v)
  cases inv
  · exact hd.congr (Filter.Eventually.of_forall fun w => ((hY w.1 w.2.1 w.2.2).1).symm)
  · exact (hd.inv (hne _ _)).congr
      (Filter.Eventually.of_forall fun w => ((hY w.1 w.2.1 w.2.2).2).symm)

/-- Unconditional proof of `T_6_2_an49_regularity`. -/
theorem S_6_2_an49_regularity_gen_v1_v1 : T_6_2_an49_regularity_gen_v1 := by
  unfold T_6_2_an49_regularity_gen_v1
  intro k P a W N Tc δ Rd r rg aff δ₁ R₁ η m r' m₁ m₂ hm₁ hm₁₂ hrr hmm hmg cK hK Yd dens opt
    hYdens hEv hsup han hne hcm hO
  have hall : ∀ s, StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₂)
      (fun p ε => an49WithOptics (Yd dens p ε) (opt p ε)) s := by
    intro s
    cases s with
    | moser i inv q => exact hsup dens r' m₂ hrr hmm hmg (.moser i inv q) trivial
    | moserMultiplier i inv => exact hsup dens r' m₂ hrr hmm hmg (.moserMultiplier i inv) trivial
    | contact i j q => exact (hcm dens r' m₂ hrr hmm hmg i j).1 q
    | multiplier i j inv => exact (hcm dens r' m₂ hrr hmm hmg i j).2.1 inv
    | graph i => exact hsup dens r' m₂ hrr hmm hmg (.graph i) trivial
    | graphBeforeEvaluation i =>
        exact hsup dens r' m₂ hrr hmm hmg (.graphBeforeEvaluation i) trivial
    | graphDirectionInverse i q =>
        exact hsup dens r' m₂ hrr hmm hmg (.graphDirectionInverse i q) trivial
    | evaluation inv q => exact an49r_evaluation_analytic hrr (hEv dens) inv q
    | density inv => exact an49r_density_analytic hrr (hYdens dens) han hne inv
    | cauchy i q => exact hO (.cauchy i q) trivial
    | hit i j q => exact hO (.hit i j q) trivial
    | hitTime i j => exact hO (.hitTime i j) trivial
    | optical i j inv b c => exact hO (.optical i j inv b c) trivial
    | affine i j q => exact hO (.affine i j q) trivial
  obtain ⟨L, hL⟩ := an49r_allBound cK hK hm₁ hm₁₂ hall
  refine ⟨L, fun bound hb Gt Ht It Xt Tt comparison => ?_⟩
  refine ⟨fun s => an49r_analytic_mono hm₁₂.le s (hall s), fun p hp s x hx => ?_,
    fun p hp s x hx ε hε => (hL s p hp x hx ε hε).trans hb⟩
  exact an49r_storedAmplitude s (an49r_analytic_mono hm₁₂.le s (hall s)) p hp x hx

end ProjectiveTwistorEinsteinGerms.Cards
