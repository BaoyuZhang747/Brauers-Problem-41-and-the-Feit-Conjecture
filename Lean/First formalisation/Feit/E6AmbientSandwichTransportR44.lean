import Feit.E6AmbientHeckeFieldR44

/-! The actual graph permutation on K[G]e carries a sandwich to the
sandwich at the transported representative. This is the original geometric
entry needed before the supported-line scalar comparison; no desired
Hecke-generator conjugation is assumed. -/
noncomputable section
namespace Feit.E6AmbientSandwichTransportR44
open E6AmbientHeckeFieldR44

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem sandwich_covariance (f : A ≃ₐ[K] A) (e : A) (he : f e = e) (a : A) :
    (onPrincipalSpace f e he).toLinearMap * sandwichOperator e a =
      sandwichOperator e (f a) * (onPrincipalSpace f e he).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change f (x.val * (e * a * e)) = f x.val * (e * f a * e)
  simp only [map_mul, he]

theorem sandwich_conjugates (f : A ≃ₐ[K] A) (e : A) (he : f e = e) (a : A) :
    (onPrincipalSpace f e he).toLinearMap * sandwichOperator e a *
      (onPrincipalSpace f e he).symm.toLinearMap = sandwichOperator e (f a) := by
  rw [sandwich_covariance, mul_assoc]
  have hi : (onPrincipalSpace f e he).toLinearMap *
      (onPrincipalSpace f e he).symm.toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    exact (onPrincipalSpace f e he).apply_symm_apply x
  rw [hi, mul_one]

theorem sandwich_scaled (e a b : A) (c : K)
    (h : e * a * e = c • (e * b * e)) :
    sandwichOperator (K := K) e a = c • sandwichOperator (K := K) e b := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val * (e * a * e) = c • (x.val * (e * b * e))
  rw [h, mul_smul_comm]

section GroupAlgebra
variable {G : Type*} [Group G] (B : Subgroup G) [Fintype B]
  (a : MulAut G) (aB : MulAut B)
  (hB : ∀ b : B, a (b : G) = (aB b : G))
  (theta : B → K) (htheta : ∀ b, theta (aB b) = theta b)

/-- Literal original graph action, before replacing its representative. -/
theorem original_representative_conjugates (n : G) :
    (fieldOperator B a aB hB theta htheta).toLinearMap *
      sandwichOperator (weightedAverage B theta) (MonoidAlgebra.single n (1 : K)) *
      (fieldOperator B a aB hB theta htheta).symm.toLinearMap =
    sandwichOperator (weightedAverage B theta) (MonoidAlgebra.single (a n) (1 : K)) := by
  simpa only [fieldOperator, MonoidAlgebra.domCongr_single] using
    sandwich_conjugates (MonoidAlgebra.domCongr K K a) (weightedAverage B theta)
      (weightedAverage_fixed B a aB hB theta htheta) (MonoidAlgebra.single n (1 : K))

end GroupAlgebra
end Feit.E6AmbientSandwichTransportR44
