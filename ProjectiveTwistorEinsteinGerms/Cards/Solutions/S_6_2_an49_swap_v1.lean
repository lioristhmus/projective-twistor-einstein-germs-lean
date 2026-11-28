module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_swap

/-!
# Proof solution for `T_6_2_an49_swap` (Supplier #3, Section 6.2)

Self-contained unconditional proof of `AN49SwapStatement` (`T_6_2_an49_swap`, 0 `uses`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private theorem s_an34_ite_pos {α : Sort*} {c : Prop} {inst : Decidable c} {a b : α} (h : c) :
    @ite α c inst a b = a := by
  split
  · rfl
  · contradiction

private theorem s_an34Sky_of_mem {ι : Type} {r : ℝ}
    {Qin Qout : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (h : x ∈ Metric.ball (0 : MPt) r) (a b : Bool) (u : ℂ × ℂ) :
    an49MixSky r Qin Qout x a b u = Qin x a b u :=
  s_an34_ite_pos h

private theorem s_an34Sky_eq_on {ι : Type} {r : ℝ}
    {Qin Qout : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (h : x ∈ Metric.ball (0 : MPt) r) : an49MixSky r Qin Qout x = Qin x :=
  funext fun a => funext fun b => funext fun u => s_an34Sky_of_mem h a b u

private theorem s_an34_eventuallyEq_prod {ι β : Type}
    {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {W : Set MPt} (hW : IsOpen W) (hQ : ∀ x ∈ W, Q' x = Q x) (a b : Bool)
    {y : MPt × (ℂ × ℂ)} (hy : y.1 ∈ W) (F : ι × (Fin 5 → ℂ) → β) :
    (fun y' : MPt × (ℂ × ℂ) => F (Q' y'.1 a b y'.2)) =ᶠ[𝓝 y]
      (fun y' : MPt × (ℂ × ℂ) => F (Q y'.1 a b y'.2)) := by
  have hm : W ×ˢ (Set.univ : Set (ℂ × ℂ)) ∈ 𝓝 y :=
    (hW.prod isOpen_univ).mem_nhds (Set.mem_prod.2 ⟨hy, Set.mem_univ _⟩)
  filter_upwards [hm] with y' hy'
  show F (Q' y'.1 a b y'.2) = F (Q y'.1 a b y'.2)
  rw [hQ y'.1 (Set.mem_prod.1 hy').1]

private theorem s_an34_skyKod_congr {ι : Type} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {W : Set MPt} (hW : IsOpen W)
    (hQ : ∀ x ∈ W, Q' x = Q x) {x : MPt} (hx : x ∈ W) :
    skyKod φ α Q' x = skyKod φ α Q x := by
  funext _v a b z j
  have he : (fun x' => atlasCoord φ (Q' x' a b z) j) =ᶠ[𝓝 x]
      (fun x' => atlasCoord φ (Q x' a b z) j) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    show atlasCoord φ (Q' y a b z) j = atlasCoord φ (Q y a b z) j
    rw [hQ y hy]
  unfold skyKod
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) he, hQ x hx]

private theorem s_an34_fderivProd_congr {ι : Type} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {W : Set MPt} (hW : IsOpen W)
    (hQ : ∀ x ∈ W, Q' x = Q x) {x : MPt} (hx : x ∈ W) (a b : Bool) (z : ℂ × ℂ) (j : ι) :
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q' y.1 a b y.2) j) (x, z) =
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (x, z) :=
  Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ)
    (s_an34_eventuallyEq_prod hW hQ a b (y := (x, z)) hx (fun p => atlasCoord φ p j))

private theorem s_an34_isSkyAt_congr {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ} {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {W : Set MPt} (hW : IsOpen W) (hQ : ∀ x ∈ W, Q' x = Q x) {x : MPt} (hx : x ∈ W)
    (h : IsSkyAt O φ α c Q x) : IsSkyAt O φ α c Q' x := by
  have e1 : Q' x = Q x := hQ x hx
  have e2 : skyKod φ α Q' x = skyKod φ α Q x := s_an34_skyKod_congr hW hQ hx
  unfold IsSkyAt at h ⊢
  rw [e1, e2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun a b z j hj => ?_⟩
  rw [s_an34_fderivProd_congr hW hQ hx a b z j]
  exact h7 a b z j hj

private theorem s_an34_isRayFrameAt_congr {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ} {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    {A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)} {ιI ξ : MPt → (Fin 6 → ℂ)}
    {Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ}
    {W : Set MPt} (hW : IsOpen W) (hQ : ∀ x ∈ W, Q' x = Q x) {x : MPt} (hx : x ∈ W)
    (h : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) :
    IsRayFrameAt O φ Q' G H I Y T E A ιI ξ Hm x := by
  have e1 : Q' x = Q x := hQ x hx
  unfold IsRayFrameAt at h ⊢
  rw [e1]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun a b z i hi => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h4 a b z i hi
  refine ⟨g1, g2, g3, g4, g5, fun v w hvw => g6 v w ?_⟩
  rw [← s_an34_fderivProd_congr hW hQ hx a b z i]
  exact hvw

private theorem s_an34_atlasHolOn_congr {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {W W₀ : Set MPt} (hW : IsOpen W)
    (hQ : ∀ x ∈ W, Q' x = Q x) (a b : Bool)
    (h : IsAtlasHolOn O φ (W₀ ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)) :
    IsAtlasHolOn O φ ((W₀ ∩ W) ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q' y.1 a b y.2) := by
  intro y hy
  obtain ⟨⟨hy0, hyW⟩, -⟩ := hy
  obtain ⟨j, hev, hdiff⟩ := h y (Set.mem_prod.2 ⟨hy0, Set.mem_univ _⟩)
  refine ⟨j, ?_, ?_⟩
  · filter_upwards [hev, s_an34_eventuallyEq_prod hW hQ a b hyW (fun p => p)] with y' h1 h2
    have h2' : Q' y'.1 a b y'.2 = Q y'.1 a b y'.2 := h2
    show AtlasInChart O (Q' y'.1 a b y'.2) j
    rw [h2']
    exact h1
  · exact hdiff.congr_of_eventuallyEq
      (s_an34_eventuallyEq_prod hW hQ a b hyW (fun p => atlasCoord φ p j))

private theorem s_an34_isRayObject_congr {ι : Type} {Λ : ℂ} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q Q' : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ} {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {W : Set MPt} (hW : IsOpen W) (h0 : (0 : MPt) ∈ W) (hQ : ∀ x ∈ W, Q' x = Q x)
    (h : IsRayObject Λ U O φ α c Q G H I Y T) : IsRayObject Λ U O φ α c Q' G H I Y T := by
  have e0 : Q' 0 = Q 0 := hQ 0 h0
  have k0 : skyKod φ α Q' 0 = skyKod φ α Q 0 := s_an34_skyKod_congr hW hQ h0
  unfold IsRayObject IsRayData IsSkyIncidence at h ⊢
  rw [e0, k0]
  obtain ⟨⟨⟨hat, hco, ⟨W₀, hW₀, hhol⟩, hsky⟩, hb, hq, hs, ha, hI, hYT, hE, hev⟩,
    ⟨E, A, ιI, ξ, Hm, hfr, hmet⟩, hr1, hr2⟩ := h
  refine ⟨⟨⟨hat, hco, ⟨W₀ ∩ W, Filter.inter_mem hW₀ (hW.mem_nhds h0),
    fun a b => s_an34_atlasHolOn_congr hW hQ a b (hhol a b)⟩, ?_⟩,
    hb, hq, hs, ha, hI, hYT, hE, ?_⟩, ⟨E, A, ιI, ξ, Hm, ?_, hmet⟩, hr1, hr2⟩
  · filter_upwards [hsky, hW.eventually_mem h0] with x hx1 hx2
    exact s_an34_isSkyAt_congr hW hQ hx2 hx1
  · filter_upwards [hev, hW.eventually_mem h0] with x hx1 hx2
    rw [hQ x hx2]
    exact hx1
  · filter_upwards [hfr, hW.eventually_mem h0] with x hx1 hx2
    exact ⟨s_an34_isRayFrameAt_congr hW hQ hx2 hx1.1, hx1.2⟩

private theorem s_an34_isRayComparison_congr {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q Qn : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)}
    {G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {ψ : MPt → MPt} {V : ι → Set (Fin 5 → ℂ)} {V' : κ → Set (Fin 5 → ℂ)}
    {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    {B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {W : Set MPt} (hW : IsOpen W) (h0 : (0 : MPt) ∈ W) (hQ : ∀ x ∈ W, Qn x = Q x)
    (h : IsRayComparison U O φ α Q G H I Y T U' O' φ' α' Q' G' H' I' Y' T' ψ V V' f f' B) :
    IsRayComparison U O φ α Qn G H I Y T U' O' φ' α' Q' G' H' I' Y' T' ψ V V' f f' B := by
  have e0 : Qn 0 = Q 0 := hQ 0 h0
  unfold IsRayComparison at h ⊢
  rw [e0]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, h12, h13, h14⟩
  filter_upwards [h11, hW.eventually_mem h0] with x hx1 hx2
  rw [hQ x hx2]
  exact hx1

private theorem s_an34_chartNormalization_swap {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} (phys S : RayTuple K5Chart)
    (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (h : IsLaunchChartNormalization P D Y phys S) :
    IsLaunchChartNormalization P D Y phys
      (an49ReplaceSky S (an49MixSky D.pointRadius (an49SkyOf S) Qout)) := by
  obtain ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀⟩ := phys
  obtain ⟨U, O, φ, α, c, Q, G, H, I, X, T⟩ := S
  show IsLaunchChartNormalization P D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
    (U, O, φ, α, c, an49MixSky D.pointRadius Q Qout, G, H, I, X, T)
  unfold IsLaunchChartNormalization at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  rw [s_an34Sky_eq_on hx]
  exact h3 x hx

private theorem s_an34_pushedForwardSkies_swap {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (phys S : RayTuple K5Chart) (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (h : IsPushedForwardSkies D Y phys S) :
    IsPushedForwardSkies D Y phys
      (an49ReplaceSky S (an49MixSky D.pointRadius (an49SkyOf S) Qout)) := by
  obtain ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀⟩ := phys
  obtain ⟨U, O, φ, α, c, Q, G, H, I, X, T⟩ := S
  show IsPushedForwardSkies D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
    (U, O, φ, α, c, an49MixSky D.pointRadius Q Qout, G, H, I, X, T)
  unfold IsPushedForwardSkies at h ⊢
  intro x hx a b u
  rw [s_an34Sky_eq_on hx]
  exact h x hx a b u

private theorem s_an34_centralStorage_swap {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (S : RayTuple K5Chart) (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (hr : 0 < D.pointRadius) (h : IsActualCentralStorage D Y S) :
    IsActualCentralStorage D Y
      (an49ReplaceSky S (an49MixSky D.pointRadius (an49SkyOf S) Qout)) := by
  obtain ⟨U, O, φ, α, c, Q, G, H, I, X, T⟩ := S
  show IsActualCentralStorage D Y (U, O, φ, α, c, an49MixSky D.pointRadius Q Qout, G, H, I, X, T)
  unfold IsActualCentralStorage at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7⟩
  rw [s_an34Sky_eq_on (Metric.mem_ball_self hr)]
  exact h5

private theorem s_an34_geometry_swap {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (S : RayTuple K5Chart) (Qn : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (h : IsStoredRayGeometry D Y S) : IsStoredRayGeometry D Y (an49ReplaceSky S Qn) := by
  obtain ⟨U, O, φ, α, c, _, G, H, I, X, T⟩ := S
  show IsStoredRayGeometry D Y (U, O, φ, α, c, Qn, G, H, I, X, T)
  unfold IsStoredRayGeometry at h ⊢
  exact h

private theorem s_an34_cauchySection_swap {Y : StoredRayTuple ℂ}
    (S : RayTuple K5Chart) (Qn : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (h : IsStoredCauchySection Y S) : IsStoredCauchySection Y (an49ReplaceSky S Qn) := by
  obtain ⟨U, O, φ, α, c, _, G, H, I, X, T⟩ := S
  show IsStoredCauchySection Y (U, O, φ, α, c, Qn, G, H, I, X, T)
  unfold IsStoredCauchySection at h ⊢
  exact h

private theorem s_an34_conjugateOverlaps_swap {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (phys S : RayTuple K5Chart) (Qn : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (h : IsConjugateNormalizedOverlaps D Y phys S) :
    IsConjugateNormalizedOverlaps D Y phys (an49ReplaceSky S Qn) := by
  obtain ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀⟩ := phys
  obtain ⟨U, O, φ, α, c, _, G, H, I, X, T⟩ := S
  show IsConjugateNormalizedOverlaps D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
    (U, O, φ, α, c, Qn, G, H, I, X, T)
  unfold IsConjugateNormalizedOverlaps at h ⊢
  exact h

private theorem s_an34_isRayObjectT_swap {Λ : ℂ} (S : RayTuple K5Chart)
    (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) {r : ℝ} (hr : 0 < r)
    (h : IsRayObjectT Λ S) :
    IsRayObjectT Λ (an49ReplaceSky S (an49MixSky r (an49SkyOf S) Qout)) := by
  obtain ⟨U, O, φ, α, c, Q, G, H, I, X, T⟩ := S
  have hQ : ∀ x ∈ Metric.ball (0 : MPt) r, an49MixSky r Q Qout x = Q x :=
    fun x hx => s_an34Sky_eq_on hx
  have h' : IsRayObject Λ U O φ α c Q G H I X T := h
  exact s_an34_isRayObject_congr Metric.isOpen_ball (Metric.mem_ball_self hr) hQ h'

private theorem s_an34_isRayComparisonT_swap (S S' : RayTuple K5Chart)
    (cmp : RayHom K5Chart K5Chart) (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    {r : ℝ} (hr : 0 < r) (h : IsRayComparisonT S S' cmp) :
    IsRayComparisonT (an49ReplaceSky S (an49MixSky r (an49SkyOf S) Qout)) S' cmp := by
  obtain ⟨U, O, φ, α, _, Q, G, H, I, X, T⟩ := S
  obtain ⟨U', O', φ', α', _, Q', G', H', I', X', T'⟩ := S'
  obtain ⟨ψ, V, V', f, f', B⟩ := cmp
  have hQ : ∀ x ∈ Metric.ball (0 : MPt) r, an49MixSky r Q Qout x = Q x :=
    fun x hx => s_an34Sky_eq_on hx
  have h' : IsRayComparison U O φ α Q G H I X T U' O' φ' α' Q' G' H' I' X' T'
      ψ V V' f f' B := h
  exact s_an34_isRayComparison_congr Metric.isOpen_ball (Metric.mem_ball_self hr) hQ h'

private theorem s_an34_launchCore_swap {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (hr : 0 < B.D.pointRadius) (core : AN49LaunchCore P a W B) :
    AN49LaunchCore P a W (an49SwapSky B Qout) := by
  obtain ⟨h1, h2, h3, h4, h5, amp⟩ := core
  refine ⟨h1, h2, h3, h4, h5, fun p hp ε hε => ?_⟩
  obtain ⟨ra, mo, cn, cs, cd, ps, co⟩ := amp p hp ε hε
  exact ⟨ra, mo, s_an34_chartNormalization_swap (W.ray p ε) (B.ray p ε) (Qout p ε) cn,
    s_an34_centralStorage_swap (B.ray p ε) (Qout p ε) hr cs, cd,
    s_an34_pushedForwardSkies_swap (W.ray p ε) (B.ray p ε) (Qout p ε) ps,
    s_an34_conjugateOverlaps_swap (W.ray p ε) (B.ray p ε)
      (an49MixSky B.D.pointRadius (an49SkyOf (B.ray p ε)) (Qout p ε)) co⟩

/-- Unconditional proof of `T_6_2_an49_swap` (`AN49SwapStatement`, 0 `uses`). -/
theorem S_6_2_an49_swap_v1 : T_6_2_an49_swap := by
  intro k P a W B Qout hr core reg rest optics
  obtain ⟨hn, hb, hT1, hT2, hcore, amp⟩ := s_an34_launchCore_swap Qout hr core
  refine ⟨hn, hb, hT1, hT2, hcore, reg.1, reg.2.1, reg.2.2, fun p hp ε hε => ?_⟩
  obtain ⟨ra, mo, cn, cs, cd, ps, co⟩ := amp p hp ε hε
  obtain ⟨am, ge, cy, ro, rc, rb, ht⟩ := rest p hp ε hε
  exact ⟨ra, mo, cn, am,
    s_an34_geometry_swap (B.ray p ε)
      (an49MixSky B.D.pointRadius (an49SkyOf (B.ray p ε)) (Qout p ε)) ge,
    s_an34_cauchySection_swap (B.ray p ε)
      (an49MixSky B.D.pointRadius (an49SkyOf (B.ray p ε)) (Qout p ε)) cy,
    cs, optics p hp ε hε, s_an34_isRayObjectT_swap (B.ray p ε) (Qout p ε) hr ro,
    s_an34_isRayComparisonT_swap (B.ray p ε) (W.ray p ε) (B.comparison p ε) (Qout p ε) hr rc,
    rb, cd, ht, ps, co⟩

end ProjectiveTwistorEinsteinGerms.Cards
