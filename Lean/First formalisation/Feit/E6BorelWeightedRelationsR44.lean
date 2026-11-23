import Feit.E6AmbientHeckeFieldR44

/-! Literal Borel eigenrelations for the original weighted group-algebra
average. Left and right multiplication are computed by reindexing the same
B and the same linear character theta. Consequently changing a normalizer
representative by B-elements changes its sandwich by the exact theta scalar.
No idempotence, semisimplicity, Hecke presentation or support-line conclusion
is assumed. The original E6 B, theta and graph representative data remain
in the caller. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E6BorelWeightedRelationsR44
open E6AmbientHeckeFieldR44

variable {K G : Type*} [Field K] [Group G] (B : Subgroup G) [Fintype B]
  (theta : B →* Kˣ)

abbrev average : MonoidAlgebra K G :=
  weightedAverage B (fun b => (theta b : K))

private theorem left_sum (b : B) :
    MonoidAlgebra.single (b : G) (1 : K) *
        (∑ x : B, MonoidAlgebra.single (x : G) (theta x⁻¹ : K)) =
      (theta b : K) • ∑ x : B, MonoidAlgebra.single (x : G) (theta x⁻¹ : K) := by
  rw [Finset.mul_sum, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft b)
  intro x
  change MonoidAlgebra.single (b : G) (1 : K) *
      MonoidAlgebra.single (x : G) (theta x⁻¹ : K) =
    (theta b : K) • MonoidAlgebra.single ((b * x : B) : G) (theta (b * x)⁻¹ : K)
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single', Subgroup.coe_mul]
  congr 1
  have h : theta b * theta (b * x)⁻¹ = theta x⁻¹ := by
    simp [mul_comm, mul_left_comm, mul_assoc]
  simpa only [Units.val_mul] using (congrArg (fun z : Kˣ => (z : K)) h).symm

private theorem right_sum (b : B) :
    (∑ x : B, MonoidAlgebra.single (x : G) (theta x⁻¹ : K)) *
        MonoidAlgebra.single (b : G) (1 : K) =
      (theta b : K) • ∑ x : B, MonoidAlgebra.single (x : G) (theta x⁻¹ : K) := by
  rw [Finset.sum_mul, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro x
  change MonoidAlgebra.single (x : G) (theta x⁻¹ : K) *
      MonoidAlgebra.single (b : G) (1 : K) =
    (theta b : K) • MonoidAlgebra.single ((x * b : B) : G) (theta (x * b)⁻¹ : K)
  rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single', Subgroup.coe_mul]
  congr 1
  have h : theta b * theta (x * b)⁻¹ = theta x⁻¹ := by
    simp [mul_comm, mul_left_comm, mul_assoc]
  simpa only [Units.val_mul] using (congrArg (fun z : Kˣ => (z : K)) h).symm

/-- Left multiplication by the original Borel element has its theta value. -/
theorem left_eigen (b : B) :
    MonoidAlgebra.single (b : G) (1 : K) * average B theta =
      (theta b : K) • average B theta := by
  unfold average weightedAverage
  rw [mul_smul_comm, left_sum B theta b]
  exact smul_comm _ _ _

/-- The same theta value occurs for right multiplication. -/
theorem right_eigen (b : B) :
    average B theta * MonoidAlgebra.single (b : G) (1 : K) =
      (theta b : K) • average B theta := by
  unfold average weightedAverage
  rw [smul_mul_assoc, right_sum B theta b]
  exact smul_comm _ _ _

/-- The literal coefficient under a two-sided change of representative. -/
theorem representative_shift (b1 b2 : B) (n : G) :
    average B theta * MonoidAlgebra.single ((b1 : G) * n * (b2 : G)) (1 : K) *
        average B theta =
      ((theta b1 : K) * (theta b2 : K)) •
        (average B theta * MonoidAlgebra.single n (1 : K) * average B theta) := by
  have hs : MonoidAlgebra.single ((b1 : G) * n * (b2 : G)) (1 : K) =
      MonoidAlgebra.single (b1 : G) (1 : K) * MonoidAlgebra.single n (1 : K) *
        MonoidAlgebra.single (b2 : G) (1 : K) := by
    simp only [MonoidAlgebra.single_mul_single, one_mul]
  rw [hs]
  calc
    _ = (average B theta * MonoidAlgebra.single (b1 : G) (1 : K)) *
        MonoidAlgebra.single n (1 : K) *
        (MonoidAlgebra.single (b2 : G) (1 : K) * average B theta) := by
          simp only [mul_assoc]
    _ = ((theta b1 : K) • average B theta) * MonoidAlgebra.single n (1 : K) *
        ((theta b2 : K) • average B theta) := by
          rw [right_eigen, left_eigen]
    _ = _ := by rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

end Feit.E6BorelWeightedRelationsR44
