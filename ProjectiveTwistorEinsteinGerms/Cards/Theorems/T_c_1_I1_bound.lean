module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The iterated `y^1`-primitive `I_1` of the proof of Lemma C.1 gains a factorial: if
`‖h(x^0, w, x^2, x^3)‖ ≤ N` for every `w` with `‖w‖ ≤ ‖x^1‖`, then
`‖I_1^n h (x)‖ ≤ N ‖x^1‖^n / n!` (no regularity of `h` is needed). -/
def T_c_1_I1_bound : Prop :=
  ∀ (n : ℕ) (h : C1Pt → ℂ) (N : ℝ) (x : C1Pt),
    (∀ w : ℂ, ‖w‖ ≤ ‖x 1‖ → ‖h (Function.update x 1 w)‖ ≤ N) →
      ‖(c1I1^[n] h) x‖ ≤ N * ‖x 1‖ ^ n / (n.factorial : ℝ)

end ProjectiveTwistorEinsteinGerms.Cards
