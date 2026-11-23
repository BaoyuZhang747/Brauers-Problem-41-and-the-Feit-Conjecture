import Feit.RadicalAverageTranslationR14

/-! Coefficient return for the literal Carter average, with rational scaling.
The same source scalar survives composition with the original transport.
No assertion about root geometry or normalized gallery composition is assumed. -/
noncomputable section
namespace Feit.CarterThetaCoefficientReturnR14
open RadicalAverageTranslationR14 RadicalAverageProductCompositionR14
open RadicalSemilinearReturnR13 CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]
  (σ : K ≃+* K) (S : V ≃ₛₗ[RingHomClass.toRingHom σ] V)

theorem pointwise_translate (n : G) (f : G → V) :
    pointwise σ S (translate (K := K) n f) =
      translate (K := K) n (pointwise σ S f) := rfl

theorem pointwise_theta (U : Subgroup G) (n : G) (f : G → V) :
    pointwise σ S (theta (K := K) U n f) =
      theta (K := K) U n (pointwise σ S f) := by
  change pointwise σ S (((Nat.card U : K)⁻¹ • radical (K := K) U) (translate (K := K) n f)) = _
  rw [pointwise_normalized_radical, pointwise_translate]
  rfl

variable [CharZero K]

def rationalTheta (U : Subgroup G) (n : G) (s : ℚ) : Module.End K (G → V) :=
  (s : K) • theta (K := K) U n

theorem pointwise_rationalTheta (U : Subgroup G) (n : G) (s : ℚ) (f : G → V) :
    pointwise σ S (rationalTheta (K := K) U n s f) =
      rationalTheta (K := K) U n s (pointwise σ S f) := by
  change pointwise σ S ((s : K) • theta (K := K) U n f) =
    (s : K) • theta (K := K) U n (pointwise σ S f)
  rw [(pointwise σ S).map_smulₛₗ, pointwise_theta]
  simp only [map_ratCast]

theorem rationalTheta_transport_return (U : Subgroup G) (n : G) (s : ℚ)
    (a : MulAut G) (T : Module.End K V) (c : K)
    (hT : ∀ v, S (T v) = c • T (S v)) (f : G → V) :
    pointwise σ S ((rationalTheta (K := K) U n s).comp (transport a T) f) =
      c • (rationalTheta (K := K) U n s).comp (transport a T) (pointwise σ S f) := by
  change pointwise σ S (rationalTheta (K := K) U n s (transport a T f)) = _
  rw [pointwise_rationalTheta, pointwise_transport σ S a T c hT]
  exact (rationalTheta (K := K) U n s).map_smul c _

end Feit.CarterThetaCoefficientReturnR14
