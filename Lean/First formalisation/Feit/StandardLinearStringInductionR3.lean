import Feit.JordanStringLinearCharactersR3
import Feit.StandardMatrixReindexConjugationR3
import Feit.StandardLinearInductionR3

/-! Equal-length row reindexing gives the same actual induced character in
the common GL. The change in coordinate equivalence is an explicit inner
conjugation, so invariance follows from the actual representation character. -/

noncomputable section
namespace Feit.StandardLinearStringInductionR3
open CenteredJordanSumR2 JordanStringReindexR3 JordanStringMatrixReindexR3
open StandardLinearInductionR3 MatrixPermutationConjugationR3

variable (K : Type) [Field K] [Finite K]
    {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))
    (n : ℕ) (hsize : ∑ s, lengths s = n) (hsize' : ∑ t, lengths' t = n)

def permutation : Equiv.Perm (Fin n) :=
  StandardMatrixReindexConjugationR3.coordinatePermutation
    (StandardLinearInductionR3.indexEquiv lengths n hsize)
    (StandardLinearInductionR3.indexEquiv lengths' n hsize')
    (JordanStringReindexR3.indexEquiv lengths lengths' e hlen)

theorem ambient_identity (u : (Matrix (Index lengths') (Index lengths') K)ˣ) :
    ambientEquiv K lengths n hsize (unitEquiv K lengths lengths' e hlen u) =
      permutationUnit K (permutation lengths lengths' e hlen n hsize hsize') *
        ambientEquiv K lengths' n hsize' u *
          (permutationUnit K (permutation lengths lengths' e hlen n hsize hsize'))⁻¹ :=
  StandardMatrixReindexConjugationR3.coordinates K _ _ _ u

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

include e hlen in
theorem induced_eq (g : generalLinear K n) :
    induced K lengths n hsize p g = induced K lengths' n hsize' p g := by
  let u := (ambientEquiv K lengths' n hsize').symm g
  let P := permutationUnit K (permutation lengths lengths' e hlen n hsize hsize')
  have hc : induced K lengths n hsize p (P * g * P⁻¹) = induced K lengths n hsize p g := by
    rw [← inducedRepresentation_character]
    exact Representation.char_conj (inducedRepresentation K lengths n hsize p) g P
  have h := induced_transport K lengths n hsize p (unitEquiv K lengths lengths' e hlen u)
  rw [JordanStringLinearCharactersR3.induced_transport K lengths lengths' e hlen p] at h
  rw [← induced_transport K lengths' n hsize' p u] at h
  have hu : ambientEquiv K lengths' n hsize' u = g := (ambientEquiv K lengths' n hsize').apply_symm_apply g
  rw [ambient_identity K lengths lengths' e hlen n hsize hsize', hu] at h
  exact hc.symm.trans h

end Feit.StandardLinearStringInductionR3
