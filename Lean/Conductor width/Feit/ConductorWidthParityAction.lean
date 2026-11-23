import Feit.ConductorWidthSympExists
import Feit.ConductorWidthWeilOuterSymp

/-! The actual normalized Weyl sum implements vector negation. This proves
the missing parity covariance; no sign of a selected Weil representation
at the central involution is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthWeil

theorem heisenbergParity_lift_covariance {F E V : Type*} [Field F]
    [AddCommGroup E] [Module F E] [Fintype E] [AddCommGroup V] [Module ℂ V]
    (B : E →ₗ[F] E →ₗ[F] F) (halt : ∀ v, B v v = 0)
    (hswap : ∀ v w, B w v = -B v w) (ψ : AddChar F ℂ)
    (W : E → Module.End ℂ V)
    (hW : ∀ v w, W v * W w = ψ ((2 : F)⁻¹ * B v w) • W (v + w))
    (d : ℕ) (w : E) : heisenbergParity d W * W w = W (-w) * heisenbergParity d W := by
  have hs : (∑ v : E, W v * W w) = ∑ v : E, W (-w) * W v := by
    apply Fintype.sum_equiv (Equiv.addRight (w + w))
    intro v
    have hb : B (-w) (v + (w + w)) = B v w := by
      simp only [map_neg, LinearMap.neg_apply, map_add, halt, zero_add, add_zero,
        hswap v w, neg_neg, neg_zero]
    have hv : -w + (v + (w + w)) = v + w := by abel
    change W v * W w = W (-w) * W (v + (w + w))
    rw [hW, hW, hb, hv]
  simp only [heisenbergParity, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum, hs]

open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2
variable (q : ℕ) [Fact q.Prime]
local instance : Fintype (Space q) := Fintype.ofFinite _

theorem heisenbergRepresentation_decompose (hq : Admissible q) (h : Heisenberg q) :
    heisenbergRepresentation q hq h =
      primeCharacter q h.scalar • heisenbergRepresentation q hq (lift q h.vector) := by
  have he : centre q (Multiplicative.ofAdd h.scalar) * lift q h.vector = h := by
    apply Heisenberg.ext <;> simp [centre, lift]
  nth_rw 1 [← he]
  rw [map_mul, heisenbergRepresentation_centre]
  simp only [smul_mul_assoc, one_mul]

theorem actualParity_covariance (hq : Admissible q) (h : Heisenberg q) :
    actualParity q hq * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (parity q h) * actualParity q hq := by
  rw [heisenbergRepresentation_decompose q hq h,
    heisenbergRepresentation_decompose q hq (parity q h)]
  change actualParity q hq * (primeCharacter q h.scalar •
      heisenbergRepresentation q hq (lift q h.vector)) =
    (primeCharacter q h.scalar • heisenbergRepresentation q hq (lift q (-h.vector))) *
      actualParity q hq
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  exact heisenbergParity_lift_covariance (symplectic q) (symplectic_alternating q)
    (symplectic_neg_swap q) (primeCharacter q) _
    (heisenbergRepresentation_lift_mul q hq) (q ^ 3) h.vector

def actualParityUnit (hq : Admissible q) : (Module.End ℂ (RepresentationSpace q hq))ˣ where
  val := actualParity q hq
  inv := actualParity q hq
  val_inv := actualParity_square q hq
  inv_val := actualParity_square q hq

theorem actualParity_implements_negation (hq : Admissible q) :
    (symplecticNegation q, actualParityUnit q hq) ∈
      actionImplementers (heisenbergRepresentation q hq) (sympAction q) := by
  intro h
  apply Units.ext
  change heisenbergRepresentation q hq (sympAction q (symplecticNegation q) h) =
    actualParity q hq * heisenbergRepresentation q hq h * actualParity q hq
  rw [sympAction_negation, actualParity_covariance, mul_assoc, actualParity_square, mul_one]

end Feit.ConductorWidthWeil
