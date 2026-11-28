module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_point_inj
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_sky_basic_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- The normalized representative is the same point as the coordinate in any chart. -/
theorem S_4_2_sky_basic_v1.nsame (a c1 : Bool) (ζ : ℂ) (h : c1 = a ∨ ζ ≠ 0) :
    P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 c1 (if c1 = a then ζ else ζ⁻¹) := by
  unfold p1Normal
  by_cases hn : ‖ζ‖ ≤ 1 <;> by_cases hc : c1 = a
  · subst hc
    simp only [hn, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inr ⟨fun h' => hc h'.symm, h.resolve_left hc, rfl⟩
  · subst hc
    have hz : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    simp only [hn, ↓reduceIte]
    exact Or.inr ⟨by cases c1 <;> simp, inv_ne_zero hz, (inv_inv ζ).symm⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inl ⟨by cases a <;> cases c1 <;> simp_all, rfl⟩

theorem S_4_2_sky_basic_v1.psymm {a a' : Bool} {ζ ζ' : ℂ} (h : P1Same a ζ a' ζ') :
    P1Same a' ζ' a ζ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨Ne.symm hne, inv_ne_zero hz, (inv_inv ζ).symm⟩

theorem S_4_2_sky_basic_v1.ptrans {a a' a'' : Bool} {ζ ζ' ζ'' : ℂ} (h1 : P1Same a ζ a' ζ')
    (h2 : P1Same a' ζ' a'' ζ'') : P1Same a ζ a'' ζ'' := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hne', hz', rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne', hz', rfl⟩
  · exact Or.inr ⟨hne, hz, rfl⟩
  · refine Or.inl ⟨?_, (inv_inv ζ).symm⟩
    cases a <;> cases a' <;> cases a'' <;> simp_all

theorem S_4_2_sky_basic_v1.nself (a : Bool) (ζ : ℂ) :
    P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 a ζ := by
  simpa using S_4_2_sky_basic_v1.nsame a a ζ (Or.inl rfl)

theorem S_4_2_sky_basic_v1.cdiff (a : Bool) (ζ0 : ℂ) :
    DifferentiableAt ℂ (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) ζ0 := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ from
      funext fun ζ => by simp [h1]]
    exact differentiableAt_id
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ⁻¹ from
      funext fun ζ => by cases a <;> simp [h1]]
    exact differentiableAt_inv hz0

theorem S_4_2_sky_basic_v1.slice {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (f : MPt × (ℂ × ℂ) → ι × (Fin 5 → ℂ))
    (x : MPt) (z : ℂ × ℂ) (j : ι) (h : IsAtlasHolAt O φ f (x, z) j) :
    IsAtlasHolAt O φ (fun z' => f (x, z')) z j := by
  obtain ⟨hev, hd⟩ := h
  have ht : Tendsto (fun z' : ℂ × ℂ => ((x, z') : MPt × (ℂ × ℂ))) (𝓝 z) (𝓝 (x, z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨ht.eventually hev, hd.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩

theorem S_4_2_sky_basic_v1 (hLo : T_4_2_sky_local) (hBr : T_4_2_sky_branch)
    (hG : T_4_2_sky_glue) (hPI : T_4_2_sky_point_inj) : T_4_2_sky_basic := by
  unfold T_4_2_sky_basic
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hspec, hBH⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hle1 : ∀ a b z, ‖(skyCoord a b z).1‖ < 5 / 4 := fun a _ z =>
    lt_of_le_of_lt (S_4_2_sky_basic_v1.normal_le a z.1) (by norm_num)
  have hle2 : ∀ a b z, ‖(skyCoord a b z).2‖ < 5 / 4 := fun _ b z =>
    lt_of_le_of_lt (S_4_2_sky_basic_v1.normal_le b z.2) (by norm_num)
  have hjoint : ∀ (a b : Bool) (x : MPt) (z : ℂ × ℂ), ‖x‖ < r / 5 →
      IsAtlasHolAt (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
        (fun y : MPt × (ℂ × ℂ) => skyFamily F γ Tm r e y.1 a b y.2) (x, z)
        (e.symm (skyChart a b z)) := by
    intro a b x z hx
    obtain ⟨hval, hev⟩ := hLo g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z hx
    have hm : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => ((y.1,
        ((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹),
          (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹))) : Point × (ℂ × ℂ))) (x, z) := by
      refine differentiableAt_fst.prodMk (DifferentiableAt.prodMk ?_ ?_)
      · have hs1 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.2.1) (x, z) := by fun_prop
        exact (S_4_2_sky_basic_v1.cdiff a z.1).comp (x, z) hs1
      · have hs2 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => y.2.2) (x, z) := by fun_prop
        exact (S_4_2_sky_basic_v1.cdiff b z.2).comp (x, z) hs2
    have hmem : ((x, ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
        (if (skyChart a b z).2 = b then z.2 else z.2⁻¹))) : Point × (ℂ × ℂ)) ∈
        {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} := by
      rw [hval]
      exact ⟨hx, hle1 a b z, hle2 a b z⟩
    have hb := ((hBH (skyChart a b z)) _ hmem).differentiableAt (hSo.mem_nhds hmem)
    have hd := (hb.comp (x, z) hm).fst
    refine ⟨hev.mono fun y h => h.2.2.2.1, hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [hev] with y h
    exact h.2.2.2.2
  refine ⟨fun a b y hy => ⟨_, hjoint a b y.1 y.2 hy.1⟩, fun x hx => ⟨fun a b z =>
    ⟨_, S_4_2_sky_basic_v1.slice _ x z _ (hjoint a b x z hx)⟩, fun a b z => ?_, ?_, ?_⟩⟩
  · have h := ((hspec x (skyChart a b z) (skyCoord a b z) hx (hle1 a b z) (hle2 a b z)).1).1
    show (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1 ∈
      canonChart r (e (e.symm (skyChart a b z)))
    rw [Equiv.apply_symm_apply]
    exact h
  · intro a b z a' b' z' hs
    exact hG g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x (skyChart a b z) (skyChart a' b' z')
      (skyCoord a b z) (skyCoord a' b' z') hx (hle1 a b z) (hle2 a b z) (hle1 a' b' z')
      (hle2 a' b' z')
      ⟨S_4_2_sky_basic_v1.ptrans (S_4_2_sky_basic_v1.nself a z.1)
        (S_4_2_sky_basic_v1.ptrans hs.1 (S_4_2_sky_basic_v1.psymm (S_4_2_sky_basic_v1.nself a' z'.1))),
       S_4_2_sky_basic_v1.ptrans (S_4_2_sky_basic_v1.nself b z.2)
        (S_4_2_sky_basic_v1.ptrans hs.2 (S_4_2_sky_basic_v1.psymm (S_4_2_sky_basic_v1.nself b' z'.2)))⟩
  · intro a b z a' b' z' hsame
    have h := hPI g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x (skyChart a b z)
      (skyChart a' b' z') (skyCoord a b z) (skyCoord a' b' z') hx (hle1 a b z) (hle2 a b z)
      (hle1 a' b' z') (hle2 a' b' z') hsame
    exact ⟨S_4_2_sky_basic_v1.ptrans (S_4_2_sky_basic_v1.psymm (S_4_2_sky_basic_v1.nself a z.1))
        (S_4_2_sky_basic_v1.ptrans h.1 (S_4_2_sky_basic_v1.nself a' z'.1)),
      S_4_2_sky_basic_v1.ptrans (S_4_2_sky_basic_v1.psymm (S_4_2_sky_basic_v1.nself b z.2))
        (S_4_2_sky_basic_v1.ptrans h.2 (S_4_2_sky_basic_v1.nself b' z'.2))⟩

end ProjectiveTwistorEinsteinGerms.Cards
