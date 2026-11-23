import Feit.CenteredLinearGraphCharactersR3
import Feit.CenteredUnipotentCharacterValuesR2

/-! Source specialization of graph transport to the literal unipotent
staircase a,a-1,...,1. All length and determinant conditions are discharged.
The same original theta and eta are preserved by the actual corrected
inverse-transpose automorphism of the actual weighted matrix subgroups. -/

noncomputable section
namespace Feit.SourceLinearGraphCharactersR3
open CenteredJordanSumR2 CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open WeightedUnipotentSubgroupsR2

variable (a : ℕ) (ha : 2 ≤ a)

theorem lengths_injective : Function.Injective (uniformLengths 1 a) := by
  intro i j h
  simp only [uniformLengths, one_mul] at h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem lengths_positive (i : Fin a) : 0 < uniformLengths 1 a i := by
  simpa only [uniformLengths, one_mul] using Nat.sub_pos_of_lt i.isLt

def lastString : Fin a := ⟨a - 1, by omega⟩

theorem lastString_length : uniformLengths 1 a (lastString a ha) = 1 := by
  simp only [uniformLengths, one_mul, lastString]
  omega

variable (K : Type*) [Field K]

def conjugator := CenteredLinearGraphCharactersR3.conjugator K (uniformLengths 1 a)
  (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha)

theorem conjugator_det : (conjugator a ha K).val.det = 1 :=
  CenteredLinearGraphCharactersR3.conjugator_det K (uniformLengths 1 a)
    (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha)

def filtrationAutomorphism (d : ℤ) (hd : 0 < d) :=
  CenteredLinearGraphCharactersR3.filtrationAutomorphism K (uniformLengths 1 a)
    (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha) d hd

theorem filtrationAutomorphism_val (d : ℤ) (hd : 0 < d)
    (u : unitSubgroup K (weights (uniformLengths 1 a)) d hd) :
    (filtrationAutomorphism a ha K d hd u).val = conjugator a ha K *
      MatrixGraphFrobeniusR3.inverseTranspose u.val * (conjugator a ha K)⁻¹ :=
  CenteredLinearGraphCharactersR3.filtrationAutomorphism_val K (uniformLengths 1 a)
    (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha) d hd u

def normalAutomorphism := CenteredLinearGraphCharactersR3.normalAutomorphism K (uniformLengths 1 a)
  (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha)

variable (p : ℕ) [Fact p.Prime] [Finite K] [Algebra (ZMod p) K]

theorem theta_invariant (v : normal K (uniformLengths 1 a)) :
    theta K (uniformLengths 1 a) p (normalAutomorphism a ha K v) =
      theta K (uniformLengths 1 a) p v :=
  CenteredLinearGraphCharactersR3.normalTheta_invariant K (uniformLengths 1 a)
    (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha) p v

theorem eta_invariant (u : upper K (uniformLengths 1 a)) :
    eta K (uniformLengths 1 a) p (filtrationAutomorphism a ha K 1 zero_lt_one u) =
      eta K (uniformLengths 1 a) p u :=
  CenteredLinearGraphCharactersR3.eta_invariant K (uniformLengths 1 a)
    (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha) p u

theorem eta_domain_fixed :
    Irr.domainConjugate (filtrationAutomorphism a ha K 1 zero_lt_one)
      (eta K (uniformLengths 1 a) p) = eta K (uniformLengths 1 a) p :=
  CenteredLinearGraphCharactersR3.eta_domain_fixed K (uniformLengths 1 a)
    (lengths_injective a) (lengths_positive a) (lastString a ha) (lastString_length a ha) p

end Feit.SourceLinearGraphCharactersR3
