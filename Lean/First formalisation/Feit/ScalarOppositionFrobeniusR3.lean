import Feit.CenteredScalarOppositionR3
import Feit.CenteredUnitaryCocharacterR3

/-! Exact scalar norm equations imply that the constructed opposition
commutes with signed Frobenius on every matrix. The coefficient automorphism
need not have order two. Actual source norm solutions are constructed separately. -/

noncomputable section
namespace Feit.ScalarOppositionFrobeniusR3
open CenteredJordanSumR2 CenteredStringHermitianR2
open CenteredScalarOppositionR3 CenteredUnitaryCocharacterR3

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (b : S → Kˣ) (c : Index lengths → K)
    (hc : ∀ i, c i ≠ 0) (σ : K ≃+* K)
    (hnorm : ∀ i : Index lengths,
      σ (b i.1 : K) * (b i.1 : K) = (c (reversal lengths i) ^ 2)⁻¹)

include hnorm in
theorem opposition_signedAdjoint (X : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (signedAdjoint lengths c hc σ X) =
      signedAdjoint lengths c hc σ (opposition lengths b X) := by
  have hs (i : Index lengths) : σ (b i.1 : K) =
      (c (reversal lengths i) ^ 2)⁻¹ / (b i.1 : K) :=
    (eq_div_iff (Units.ne_zero _)).mpr (hnorm i)
  ext i j
  simp only [opposition, signedAdjoint_apply]
  change -(b i.1 : K) *
      ((c (reversal lengths j))⁻¹ * σ (X (reversal lengths i) (reversal lengths j)) *
        c (reversal lengths i)) * (b j.1 : K)⁻¹ =
    (c (reversal lengths i))⁻¹ *
      σ (-(b j.1 : K) * X (reversal lengths i) (reversal lengths j) * (b i.1 : K)⁻¹) *
        c (reversal lengths j)
  rw [map_mul, map_mul, map_neg, map_inv₀, hs i, hs j]
  field_simp [hc]

include hnorm in
theorem opposition_lieFrobenius (X : Matrix (Index lengths) (Index lengths) K) :
    opposition lengths b (-signedAdjoint lengths c hc σ X) =
      -signedAdjoint lengths c hc σ (opposition lengths b X) := by
  change (linearEquiv lengths b) (-signedAdjoint lengths c hc σ X) = _
  rw [map_neg]
  exact congrArg Neg.neg (opposition_signedAdjoint lengths b c hc σ hnorm X)

end Feit.ScalarOppositionFrobeniusR3
