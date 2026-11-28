module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_glue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One factor: the points of chart `s` that lie in chart `t` (disc if `s = t`, outside the
inner circle otherwise). -/
def S_p1p1_cech_H0_glue_v1.A (R : ℝ) (s t : Bool) : Set ℂ :=
  {z | (s = t → ‖z‖ < R) ∧ (s ≠ t → R⁻¹ < ‖z‖)}

/-- The chart of the cover containing a point, chosen factorwise. -/
def S_p1p1_cech_H0_glue_v1.tau (R : ℝ) (σ : P1P1Chart) (p : ℂ × ℂ) : P1P1Chart :=
  (if ‖p.1‖ < R then σ.1 else !σ.1, if ‖p.2‖ < R then σ.2 else !σ.2)

/-- The glued chart function: read the cochain of the chart containing the point. -/
def S_p1p1_cech_H0_glue_v1.glue (a b : ℤ) (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ)
    (σ : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  p1p1Read a b σ (S_p1p1_cech_H0_glue_v1.tau R σ p)
    (f (S_p1p1_cech_H0_glue_v1.tau R σ p)) p

theorem S_p1p1_cech_H0_glue_v1.mem_tau {R : ℝ} (hR : 1 < R) (s : Bool) (z : ℂ) :
    z ∈ S_p1p1_cech_H0_glue_v1.A R s (if ‖z‖ < R then s else !s) := by
  by_cases h : ‖z‖ < R
  · have e : (if ‖z‖ < R then s else !s) = s := by simp [h]
    rw [e]
    exact ⟨fun _ => h, fun h' => absurd rfl h'⟩
  · have e : (if ‖z‖ < R then s else !s) = !s := by simp [h]
    rw [e]
    refine ⟨fun h' => absurd h' (by cases s <;> decide), fun _ => ?_⟩
    have h1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    linarith [not_lt.mp h]

theorem S_p1p1_cech_H0_glue_v1.fne {R : ℝ} {s t : Bool} {z : ℂ}
    (h : z ∈ S_p1p1_cech_H0_glue_v1.A R s t) (hst : s ≠ t) (hR : 0 < R) : z ≠ 0 := by
  intro hz
  have h1 : R⁻¹ < ‖z‖ := h.2 hst
  rw [hz, norm_zero] at h1
  linarith [inv_pos.mpr hR]

theorem S_p1p1_cech_H0_glue_v1.fmem {R : ℝ} (hR : 0 < R) {s t u : Bool} {z : ℂ}
    (ht : z ∈ S_p1p1_cech_H0_glue_v1.A R s t) (hu : z ∈ S_p1p1_cech_H0_glue_v1.A R s u) :
    ‖p1FactorCoord s t z‖ < R ∧ (t ≠ u → R⁻¹ < ‖p1FactorCoord s t z‖) := by
  by_cases hst : s = t
  · have e : p1FactorCoord s t z = z := by simp [p1FactorCoord, hst]
    rw [e]
    refine ⟨ht.1 hst, fun htu => hu.2 ?_⟩
    rw [hst]
    exact htu
  · have e : p1FactorCoord s t z = z⁻¹ := by simp [p1FactorCoord, hst]
    have hz := ht.2 hst
    have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hR) hz
    rw [e, norm_inv]
    refine ⟨(inv_lt_comm₀ hzpos hR).mpr hz, fun htu => ?_⟩
    have hsu : s = u := by
      revert hst htu
      cases s <;> cases t <;> cases u <;> decide
    exact (inv_lt_inv₀ hR hzpos).mpr (hu.1 hsu)

theorem S_p1p1_cech_H0_glue_v1.fmove {R : ℝ} (hR : 0 < R) {s s' u : Bool} {z : ℂ}
    (hz : s ≠ s' → z ≠ 0) (h : p1FactorCoord s s' z ∈ S_p1p1_cech_H0_glue_v1.A R s' u) :
    z ∈ S_p1p1_cech_H0_glue_v1.A R s u := by
  by_cases hss : s = s'
  · have e : p1FactorCoord s s' z = z := by simp [p1FactorCoord, hss]
    rw [e] at h
    subst hss
    exact h
  · have e : p1FactorCoord s s' z = z⁻¹ := by simp [p1FactorCoord, hss]
    rw [e] at h
    have h0 := hz hss
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    refine ⟨fun hsu => ?_, fun hsu => ?_⟩
    · have h2 : R⁻¹ < ‖z⁻¹‖ := h.2 (by rw [← hsu]; exact fun h' => hss h'.symm)
      rw [norm_inv] at h2
      exact (inv_lt_inv₀ hR hzpos).mp h2
    · have hsu' : s' = u := by
        revert hss hsu
        cases s <;> cases s' <;> cases u <;> decide
      have h2 : ‖z⁻¹‖ < R := h.1 hsu'
      rw [norm_inv] at h2
      exact (inv_lt_comm₀ hzpos hR).mp h2

theorem S_p1p1_cech_H0_glue_v1.fcomp (k : ℤ) (s t u : Bool) (z : ℂ)
    (hz : (s ≠ t ∨ s ≠ u) → z ≠ 0) :
    p1FactorMult k s t z * p1FactorMult k t u (p1FactorCoord s t z) = p1FactorMult k s u z ∧
      p1FactorCoord t u (p1FactorCoord s t z) = p1FactorCoord s u z := by
  have hinv : z ≠ 0 → z ^ k * z⁻¹ ^ k = 1 := fun h0 => by
    rw [inv_zpow, mul_inv_cancel₀ (zpow_ne_zero k h0)]
  cases s <;> cases t <;> cases u
  · exact ⟨show (1 : ℂ) * 1 = 1 from mul_one 1, rfl⟩
  · exact ⟨show (1 : ℂ) * z ^ k = z ^ k from one_mul _, rfl⟩
  · exact ⟨show z ^ k * z⁻¹ ^ k = 1 from hinv (hz (Or.inl (by decide))),
      show z⁻¹⁻¹ = z from inv_inv z⟩
  · exact ⟨show z ^ k * 1 = z ^ k from mul_one _, rfl⟩
  · exact ⟨show z ^ k * 1 = z ^ k from mul_one _, rfl⟩
  · exact ⟨show z ^ k * z⁻¹ ^ k = 1 from hinv (hz (Or.inl (by decide))),
      show z⁻¹⁻¹ = z from inv_inv z⟩
  · exact ⟨show (1 : ℂ) * z ^ k = z ^ k from one_mul _, rfl⟩
  · exact ⟨show (1 : ℂ) * 1 = 1 from mul_one 1, rfl⟩

/-- Reading twice is reading once, where the coordinates in the flipped factors are nonzero. -/
theorem S_p1p1_cech_H0_glue_v1.read_comp (a b : ℤ) (σ τ ρ : P1P1Chart) (g : ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) (h1 : (σ.1 ≠ τ.1 ∨ σ.1 ≠ ρ.1) → p.1 ≠ 0)
    (h2 : (σ.2 ≠ τ.2 ∨ σ.2 ≠ ρ.2) → p.2 ≠ 0) :
    p1p1Read a b σ τ (p1p1Read a b τ ρ g) p = p1p1Read a b σ ρ g p := by
  obtain ⟨m1, c1⟩ := S_p1p1_cech_H0_glue_v1.fcomp a σ.1 τ.1 ρ.1 p.1 h1
  obtain ⟨m2, c2⟩ := S_p1p1_cech_H0_glue_v1.fcomp b σ.2 τ.2 ρ.2 p.2 h2
  show (p1FactorMult a σ.1 τ.1 p.1 * p1FactorMult b σ.2 τ.2 p.2) *
      ((p1FactorMult a τ.1 ρ.1 (p1FactorCoord σ.1 τ.1 p.1) *
          p1FactorMult b τ.2 ρ.2 (p1FactorCoord σ.2 τ.2 p.2)) *
        g (p1FactorCoord τ.1 ρ.1 (p1FactorCoord σ.1 τ.1 p.1),
          p1FactorCoord τ.2 ρ.2 (p1FactorCoord σ.2 τ.2 p.2))) =
    (p1FactorMult a σ.1 ρ.1 p.1 * p1FactorMult b σ.2 ρ.2 p.2) *
      g (p1FactorCoord σ.1 ρ.1 p.1, p1FactorCoord σ.2 ρ.2 p.2)
  rw [c1, c2, ← m1, ← m2]
  ring

/-- The glued function agrees with the reading of any chart containing the point. -/
theorem S_p1p1_cech_H0_glue_v1.key {a b : ℤ} {R : ℝ} (hR : 1 < R)
    {f : P1P1Chart → ℂ × ℂ → ℂ} (hcoc : IsP1P1Cocycle0 a b R f) (σ ρ : P1P1Chart)
    (p : ℂ × ℂ) (h1 : p.1 ∈ S_p1p1_cech_H0_glue_v1.A R σ.1 ρ.1)
    (h2 : p.2 ∈ S_p1p1_cech_H0_glue_v1.A R σ.2 ρ.2) :
    S_p1p1_cech_H0_glue_v1.glue a b R f σ p = p1p1Read a b σ ρ (f ρ) p := by
  have hR0 : 0 < R := lt_trans one_pos hR
  have ht1 := S_p1p1_cech_H0_glue_v1.mem_tau hR σ.1 p.1
  have ht2 := S_p1p1_cech_H0_glue_v1.mem_tau hR σ.2 p.2
  have hq : p1p1Coord σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p ∈
      p1p1Overlap R (S_p1p1_cech_H0_glue_v1.tau R σ p) ρ :=
    ⟨S_p1p1_cech_H0_glue_v1.fmem hR0 ht1 h1, S_p1p1_cech_H0_glue_v1.fmem hR0 ht2 h2⟩
  have hc := hcoc _ ρ _ hq
  have hc' : p1p1Read a b (S_p1p1_cech_H0_glue_v1.tau R σ p) ρ (f ρ)
      (p1p1Coord σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p) =
      f (S_p1p1_cech_H0_glue_v1.tau R σ p) (p1p1Coord σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p) :=
    sub_eq_zero.mp hc
  have hcomp := S_p1p1_cech_H0_glue_v1.read_comp a b σ (S_p1p1_cech_H0_glue_v1.tau R σ p) ρ
    (f ρ) p
    (fun h => h.elim (fun h' => S_p1p1_cech_H0_glue_v1.fne ht1 h' hR0)
      (fun h' => S_p1p1_cech_H0_glue_v1.fne h1 h' hR0))
    (fun h => h.elim (fun h' => S_p1p1_cech_H0_glue_v1.fne ht2 h' hR0)
      (fun h' => S_p1p1_cech_H0_glue_v1.fne h2 h' hR0))
  rw [← hcomp]
  show p1p1Mult a b σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p *
      f (S_p1p1_cech_H0_glue_v1.tau R σ p) (p1p1Coord σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p) =
    p1p1Mult a b σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p *
      p1p1Read a b (S_p1p1_cech_H0_glue_v1.tau R σ p) ρ (f ρ)
        (p1p1Coord σ (S_p1p1_cech_H0_glue_v1.tau R σ p) p)
  rw [hc']

/-- One factor: the multiplier and the coordinate change are holomorphic where the coordinate
does not vanish (in a cut factor). -/
theorem S_p1p1_cech_H0_glue_v1.fmult {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) (s s' : Bool) (g : X → ℂ) (S : Set X) (hg : DifferentiableOn ℂ g S)
    (hz : s ≠ s' → ∀ x ∈ S, g x ≠ 0) :
    DifferentiableOn ℂ (fun x => p1FactorMult k s s' (g x)) S ∧
      DifferentiableOn ℂ (fun x => p1FactorCoord s s' (g x)) S := by
  by_cases h : s = s'
  · have e1 : (fun x => p1FactorMult k s s' (g x)) = fun _ => (1 : ℂ) := by
      funext x
      simp [p1FactorMult, h]
    have e2 : (fun x => p1FactorCoord s s' (g x)) = g := by
      funext x
      simp [p1FactorCoord, h]
    rw [e1, e2]
    exact ⟨differentiableOn_const 1, hg⟩
  · have e1 : (fun x => p1FactorMult k s s' (g x)) = fun x => g x ^ k := by
      funext x
      simp [p1FactorMult, h]
    have e2 : (fun x => p1FactorCoord s s' (g x)) = fun x => (g x)⁻¹ := by
      funext x
      simp [p1FactorCoord, h]
    rw [e1, e2]
    exact ⟨hg.zpow (Or.inl (hz h)), hg.fun_inv (hz h)⟩

theorem S_p1p1_cech_H0_glue_v1.A_open {R : ℝ} (s t : Bool) :
    IsOpen (S_p1p1_cech_H0_glue_v1.A R s t) := by
  by_cases h : s = t
  · have e : S_p1p1_cech_H0_glue_v1.A R s t = {z : ℂ | ‖z‖ < R} := by
      ext z
      simp [S_p1p1_cech_H0_glue_v1.A, h]
    rw [e]
    exact isOpen_lt continuous_norm continuous_const
  · have e : S_p1p1_cech_H0_glue_v1.A R s t = {z : ℂ | R⁻¹ < ‖z‖} := by
      ext z
      simp [S_p1p1_cech_H0_glue_v1.A, h]
    rw [e]
    exact isOpen_lt continuous_const continuous_norm

/-- The reading of a chart cochain is holomorphic where the point lies in that chart. -/
theorem S_p1p1_cech_H0_glue_v1.read_diff {a b : ℤ} {R : ℝ} (hR : 0 < R)
    {f : P1P1Chart → ℂ × ℂ → ℂ} (hf : IsP1P1Cochain0 R f) (σ ρ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Read a b σ ρ (f ρ))
      (S_p1p1_cech_H0_glue_v1.A R σ.1 ρ.1 ×ˢ S_p1p1_cech_H0_glue_v1.A R σ.2 ρ.2) := by
  have m1 := S_p1p1_cech_H0_glue_v1.fmult a σ.1 ρ.1 (fun x : ℂ × ℂ => x.1)
    (S_p1p1_cech_H0_glue_v1.A R σ.1 ρ.1 ×ˢ S_p1p1_cech_H0_glue_v1.A R σ.2 ρ.2)
    differentiableOn_fst (fun h x hx => S_p1p1_cech_H0_glue_v1.fne hx.1 h hR)
  have m2 := S_p1p1_cech_H0_glue_v1.fmult b σ.2 ρ.2 (fun x : ℂ × ℂ => x.2)
    (S_p1p1_cech_H0_glue_v1.A R σ.1 ρ.1 ×ˢ S_p1p1_cech_H0_glue_v1.A R σ.2 ρ.2)
    differentiableOn_snd (fun h x hx => S_p1p1_cech_H0_glue_v1.fne hx.2 h hR)
  have hmaps : Set.MapsTo (fun x : ℂ × ℂ => (p1FactorCoord σ.1 ρ.1 x.1, p1FactorCoord σ.2 ρ.2 x.2))
      (S_p1p1_cech_H0_glue_v1.A R σ.1 ρ.1 ×ˢ S_p1p1_cech_H0_glue_v1.A R σ.2 ρ.2)
      (p1p1ChartDomain R) := by
    intro x hx
    show (‖p1FactorCoord σ.1 ρ.1 x.1‖ < R ∧ (False → R⁻¹ < ‖p1FactorCoord σ.1 ρ.1 x.1‖)) ∧
      (‖p1FactorCoord σ.2 ρ.2 x.2‖ < R ∧ (False → R⁻¹ < ‖p1FactorCoord σ.2 ρ.2 x.2‖))
    exact ⟨⟨(S_p1p1_cech_H0_glue_v1.fmem hR hx.1 hx.1).1, fun h => h.elim⟩,
      ⟨(S_p1p1_cech_H0_glue_v1.fmem hR hx.2 hx.2).1, fun h => h.elim⟩⟩
  exact (m1.1.fun_mul m2.1).fun_mul ((hf ρ).comp (m1.2.prodMk m2.2) hmaps)

/-- The glued functions are related by the `𝒪(a,b)` transitions. -/
theorem S_p1p1_cech_H0_glue_v1.trans {a b : ℤ} {R : ℝ} (hR : 1 < R)
    {f : P1P1Chart → ℂ × ℂ → ℂ} (hcoc : IsP1P1Cocycle0 a b R f) (σ σ' : P1P1Chart)
    (p : ℂ × ℂ) (h1 : σ.1 ≠ σ'.1 → p.1 ≠ 0) (h2 : σ.2 ≠ σ'.2 → p.2 ≠ 0) :
    S_p1p1_cech_H0_glue_v1.glue a b R f σ p =
      p1p1Read a b σ σ' (S_p1p1_cech_H0_glue_v1.glue a b R f σ') p := by
  have hR0 : 0 < R := lt_trans one_pos hR
  have hm1 := S_p1p1_cech_H0_glue_v1.mem_tau hR σ'.1 (p1p1Coord σ σ' p).1
  have hm2 := S_p1p1_cech_H0_glue_v1.mem_tau hR σ'.2 (p1p1Coord σ σ' p).2
  have hp1 : p.1 ∈ S_p1p1_cech_H0_glue_v1.A R σ.1
      (S_p1p1_cech_H0_glue_v1.tau R σ' (p1p1Coord σ σ' p)).1 :=
    S_p1p1_cech_H0_glue_v1.fmove hR0 h1 hm1
  have hp2 : p.2 ∈ S_p1p1_cech_H0_glue_v1.A R σ.2
      (S_p1p1_cech_H0_glue_v1.tau R σ' (p1p1Coord σ σ' p)).2 :=
    S_p1p1_cech_H0_glue_v1.fmove hR0 h2 hm2
  rw [S_p1p1_cech_H0_glue_v1.key hR hcoc σ _ p hp1 hp2,
    ← S_p1p1_cech_H0_glue_v1.read_comp a b σ σ'
      (S_p1p1_cech_H0_glue_v1.tau R σ' (p1p1Coord σ σ' p)) _ p
      (fun h => h.elim h1 (fun h' => S_p1p1_cech_H0_glue_v1.fne hp1 h' hR0))
      (fun h => h.elim h2 (fun h' => S_p1p1_cech_H0_glue_v1.fne hp2 h' hR0))]
  rfl

theorem S_p1p1_cech_H0_glue_v1 : T_p1p1_cech_H0_glue := by
  unfold T_p1p1_cech_H0_glue
  intro a b R f hR hf hcoc
  have hR0 : 0 < R := lt_trans one_pos hR
  refine ⟨fun i j => S_p1p1_cech_H0_glue_v1.glue a b R f (i, j), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    show Differentiable ℂ (S_p1p1_cech_H0_glue_v1.glue a b R f (i, j))
    intro p
    have hW := (S_p1p1_cech_H0_glue_v1.A_open (R := R) (i, j).1
      (S_p1p1_cech_H0_glue_v1.tau R (i, j) p).1).prod
      (S_p1p1_cech_H0_glue_v1.A_open (R := R) (i, j).2 (S_p1p1_cech_H0_glue_v1.tau R (i, j) p).2)
    have hpW : p ∈ S_p1p1_cech_H0_glue_v1.A R (i, j).1 (S_p1p1_cech_H0_glue_v1.tau R (i, j) p).1 ×ˢ
        S_p1p1_cech_H0_glue_v1.A R (i, j).2 (S_p1p1_cech_H0_glue_v1.tau R (i, j) p).2 :=
      ⟨S_p1p1_cech_H0_glue_v1.mem_tau hR (i, j).1 p.1,
        S_p1p1_cech_H0_glue_v1.mem_tau hR (i, j).2 p.2⟩
    have hd := S_p1p1_cech_H0_glue_v1.read_diff (a := a) (b := b) hR0 hf (i, j)
      (S_p1p1_cech_H0_glue_v1.tau R (i, j) p)
    exact (hd.differentiableAt (hW.mem_nhds hpW)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW.mem_nhds hpW)
        (fun q hq => S_p1p1_cech_H0_glue_v1.key hR hcoc (i, j) _ q hq.1 hq.2))
  · intro j p hp
    show S_p1p1_cech_H0_glue_v1.glue a b R f (false, j) p =
      p.1 ^ a * S_p1p1_cech_H0_glue_v1.glue a b R f (true, j) (p.1⁻¹, p.2)
    rw [S_p1p1_cech_H0_glue_v1.trans hR hcoc (false, j) (true, j) p (fun _ => hp)
      (fun h => absurd rfl h)]
    simp [p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]
  · intro i p hp
    show S_p1p1_cech_H0_glue_v1.glue a b R f (i, false) p =
      p.2 ^ b * S_p1p1_cech_H0_glue_v1.glue a b R f (i, true) (p.1, p.2⁻¹)
    rw [S_p1p1_cech_H0_glue_v1.trans hR hcoc (i, false) (i, true) p (fun h => absurd rfl h)
      (fun _ => hp)]
    simp [p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]
  · intro i j p hp
    have hp' : (‖p.1‖ < R ∧ (False → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (False → R⁻¹ < ‖p.2‖)) := hp
    show S_p1p1_cech_H0_glue_v1.glue a b R f (i, j) p = f (i, j) p
    rw [S_p1p1_cech_H0_glue_v1.key hR hcoc (i, j) (i, j) p
      ⟨fun _ => hp'.1.1, fun h => absurd rfl h⟩ ⟨fun _ => hp'.2.1, fun h => absurd rfl h⟩]
    simp [p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]

end ProjectiveTwistorEinsteinGerms.Cards
