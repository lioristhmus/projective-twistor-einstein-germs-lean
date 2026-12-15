module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H1a: Moving Germ Coordinates and Angular `tauMod`
Principal-Symbol Law on Darboux Operator Objects (`T_j_6e_h1a_moving_germ_and_tau_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY `D_j_6e_shared_beta_v1`;
single public proposition; `set_option autoImplicit false`):
for any independently admitted Darboux operator object `O` (`IsIndependentOperatorObjectV2 Lam O`
and `h4IsDarbouxCalibratedAffine (opToCalibratedAffine O)`), produces an open neighborhood
`W_st ∋ 0` on which every sky point with `IsSkyAt`, `OpIsLocallyStandardModuleAtV2`, and
`h4HasOrder0SymbolLawAt` admits:
1. Degree-0 germ coordinates `H1RootGermV1 O x i p ≃ ℂ` reading `opModPrincipal 0`;
2. The angular principal-symbol gluing law for `O.tauMod x i j` with multiplier `O.rootTrans i j x`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H1a: moving degree-0 root germ coordinates and angular `tauMod` principal-symbol
gluing law on any independently admitted Darboux operator object `O` across all `Lam : ℂ`. -/
def T_j_6e_h1a_moving_germ_and_tau_v1 : Prop :=
  ∀ {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O →
    h4IsDarbouxCalibratedAffine (opToCalibratedAffine O) →
    ∃ W_st : Set MPt, W_st ∈ 𝓝 (0 : MPt) ∧ IsOpen W_st ∧
      ∀ (x : MPt), x ∈ W_st →
        IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x →
        OpIsLocallyStandardModuleAtV2 O x →
        h4HasOrder0SymbolLawAt O x →
        (∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p ∈ O.modDom x i →
          ∃ E : H1RootGermV1 O x i p ≃ ℂ,
            ∀ v : H1RootGermRepV1 O x i p,
              E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2) ∧
        (∀ (i j : ι) (Uₐ Uᵦ : Set F1PhasePt) (Wₐ Wᵦ : Set ((ℂ × ℂ) × ℂ)),
          OpModOvPair O x i j Wᵦ Wₐ →
          OpModDomLiftsInto O x i Uₐ Wₐ →
          OpModDomLiftsInto O x j Uᵦ Wᵦ →
          ∀ (pₐ pᵦ : (ℂ × ℂ) × ℂ),
            p1p1Coord (O.modPatch i) (O.modPatch j) pₐ.1 = pᵦ.1 →
            pₐ ∈ Wₐ → pᵦ ∈ Wᵦ →
            ∀ (v : H1SymbolSection Wᵦ),
              opModPrincipal 0 (O.tauMod x i j v.val) pₐ.1 pₐ.2 =
                O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 pₐ.1 *
                  opModPrincipal 0 v.val pᵦ.1 pᵦ.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
