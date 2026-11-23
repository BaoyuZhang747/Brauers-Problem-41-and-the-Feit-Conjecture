import Feit.HeckeGeneratorLineScalarR14

/-! Only the identity and one supported generator are needed to determine the
scalar of a transported generator line. A basis of the entire commutant is
not required. Actual support independence and quadratic relations remain
separate geometric obligations. -/
noncomputable section
namespace Feit.HeckeTwoCellScalarR16

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem scalar_eq_one (T : A) (hind : LinearIndependent K ![T, (1 : A)])
    (q c : K) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (ht : T * T = (q - 1) • T + q • (1 : A))
    (hc : (c • T) * (c • T) = (q - 1) • (c • T) + q • (1 : A)) :
    c = 1 := by
  have h : (c * c) • (T * T) = ((q - 1) * c) • T + q • (1 : A) := by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul] using hc
  rw [ht, smul_add, smul_smul, smul_smul] at h
  obtain ⟨h1, h0⟩ := hind.eq_of_pair h
  have hc2 : c * c = 1 := mul_right_cancel₀ hq (by simpa using h0)
  rw [hc2, one_mul] at h1
  exact (mul_left_cancel₀ (sub_ne_zero.mpr hq1) (by simpa using h1)).symm

theorem transported_eq (f : A →ₐ[K] A) (S T : A)
    (hind : LinearIndependent K ![T, (1 : A)]) (q : K)
    (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hs : S * S = (q - 1) • S + q • (1 : A))
    (ht : T * T = (q - 1) • T + q • (1 : A))
    (hline : ∃ c : K, f S = c • T) : f S = T := by
  obtain ⟨c, hc⟩ := hline
  have h := congrArg f hs
  simp only [map_mul, map_add, map_smul, map_one, hc] at h
  have hunit := scalar_eq_one T hind q c hq hq1 ht h
  simpa only [hunit, one_smul] using hc

end Feit.HeckeTwoCellScalarR16
