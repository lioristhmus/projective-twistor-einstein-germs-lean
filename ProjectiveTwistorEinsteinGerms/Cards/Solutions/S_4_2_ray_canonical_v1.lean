module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_canonical
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_canonical_conj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_contact_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Witnesses of `T_4_2_hit_atlas` and `T_4_2_tractor_transport_exists` with `r = R`, `Tm = T`;
the conjuncts of `IsCanonicalRayOf` come from the hit transitions, the Hilbert form, the
tractor bundle core and the sky conjunct; the hit time of the bundle core is the one of
`IsHitTransition` by uniqueness. -/
theorem S_4_2_ray_canonical_v1 (hHA : T_4_2_hit_atlas) (hPx : T_4_2_tractor_transport_exists)
    (hQ : T_4_2_sky_canonical_conj) (hCT : T_4_2_hilbert_contact_core)
    (hTB : T_4_2_tractor_bundle_core) : T_4_2_ray_canonical := by
  unfold T_4_2_ray_canonical
  intro Λ g hE
  obtain ⟨F, γ, ρ₀, R, K, T, -, -, -, -, -, -, -, -, -, -, -, hD, hAt⟩ := hHA Λ g hE
  obtain ⟨hR, h3R, hRρ, hK, hball, hFr, hGf, hKb, hρb, -⟩ := id hD
  obtain ⟨P, hPt⟩ := hPx Λ g F γ ρ₀ R K T hD
  refine ⟨F, γ, P, ρ₀, R, K, T, hD, hPt, fun ι e => ?_⟩
  have hφ := (hAt R T hR le_rfl h3R le_rfl ι e).1
  refine ⟨hφ, ?_⟩
  have hCTx := hCT g F γ ρ₀ R K T R T ι e (hitTransition F γ T R e) hD hR le_rfl h3R le_rfl hφ
  obtain ⟨-, -, -, -, hH, -, hG⟩ :=
    hTB Λ g F γ P ρ₀ R K T R T ι e (hitTransition F γ T R e) hD hPt hR le_rfl h3R le_rfl hφ
  dsimp only [IsCanonicalRayOf]
  refine ⟨e, F, γ, P, ρ₀, R, R / 5, K, T, by linarith, by linarith, h3R, hRρ, hK, hball, hFr,
    hGf, hPt, hKb, hρb, fun _ => rfl, fun _ _ => rfl, ?_, fun i w _ δ => hCTx.2.1 i w δ, hH,
    fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun x hx a b z => hQ g F γ ρ₀ R K T R T ι e hD hR le_rfl h3R le_rfl x hx a b z⟩
  intro i j w hw
  obtain ⟨hφU, -, τ, -, huniq⟩ := hφ i j w hw
  obtain ⟨τ', hhit', hGτ⟩ := hG i j w hw
  refine ⟨hφU, τ', hhit', fun w' s' τ'' hw' hh => ?_, hGτ⟩
  obtain ⟨h1, h2⟩ := huniq w' s' τ'' hw' hh
  obtain ⟨-, h3⟩ := huniq _ _ τ' hφU hhit'
  exact ⟨h1, h2.trans h3.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
