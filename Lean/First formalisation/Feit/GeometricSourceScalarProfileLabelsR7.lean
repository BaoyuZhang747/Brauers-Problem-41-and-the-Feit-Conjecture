import Feit.GeometricSourceScalarFactorsR7
import Feit.ScalarLabelPointExtensionR6

/-! Every constructed scalar factor of an actual source profile carries
the original scalar partition label and multiplicity. This discharges the
original label matching through the proved SAME-psi orbit equivalence;
there is no freely supplied factor assignment or comparison premise. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceScalarProfileLabelsR7
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open SourceScalarDualOrbitsR5 ScalarLabelPointExtensionR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
  (alpha : ScalarLabels L φ m n)

theorem commonScalar_original_label (o : BoundedDualOrbits φ m ℂ n) :
    pointLabel L φ m n alpha (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o).val =
      (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha).val o := by
  let b := (boundedOrbitEquiv F L p ψ φ Q hφ hQ m hm n).symm o
  have he : boundedOrbitEquiv F L p ψ φ Q hφ hQ m hm n b = o :=
    Equiv.apply_symm_apply _ _
  have ho : Quotient.mk _ (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o) = b.val := by
    apply (scalarOrbitEquiv F L p ψ φ Q hφ hQ m hm).injective
    exact (commonScalar_orbit F L p ψ φ Q hφ hQ hpower m hm n o).trans
      (congrArg Subtype.val he).symm
  rw [pointLabel_apply]
  change FinitePointPartitionLabelsR6.extend (torusAutomorphism φ m).toEquiv alpha
    (Quotient.mk _ (commonScalar F L p ψ φ Q hφ hQ hpower m hm n o)) = _
  rw [ho, FinitePointPartitionLabelsR6.extend_apply]
  have hx := labelsEquiv_apply F L p ψ φ Q hφ hQ m hm n alpha b
  rw [he] at hx
  exact hx.symm

theorem factorScalar_original_label (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    pointLabel L φ m n alpha
      (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu c).val =
        (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha).val c.1 :=
  commonScalar_original_label F L p ψ φ Q hφ hQ hpower m hm n alpha c.1

theorem profile_factor_card
    (gamma : Profile φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha))
    (c : Cycle φ m n (profileLabel φ m n
      (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma)) :
    (pointLabel L φ m n alpha
      (factorScalar F L p ψ φ Q hφ hQ hpower m hm n
        (profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma) c).val).card =
      ((profileLabel φ m n (labelsEquiv F L p ψ φ Q hφ hQ m hm n alpha) gamma).val c.1).card := by
  rw [factorScalar_original_label, profileLabel_card]

end Feit.GeometricSourceScalarProfileLabelsR7
