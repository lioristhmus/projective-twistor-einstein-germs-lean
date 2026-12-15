module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Normalized coefficient at X^s Y^(b+t) in the formal mixed-derivative
evolution of Y^b. The normalization divides by the factorial of the total
number s+t of mixed derivatives. -/
def h5PiAdjPath (a : ℂ) (b s t : ℕ) : ℂ :=
  (-1 : ℂ)^t * h5PiBinom (2*a - (b : ℂ) - (s : ℂ)) t / (s.factorial : ℂ)

/-- Finite alternating binomial convolution used after summing over b. -/
def h5PiAdjAlternating (a n : ℂ) (j : ℕ) : ℂ :=
  ∑ b ∈ Finset.range (j+1),
    (-1 : ℂ)^b * h5PiBinom a b * h5PiBinom (n - (b : ℂ)) (j-b)

end ProjectiveTwistorEinsteinGerms.Cards
end
