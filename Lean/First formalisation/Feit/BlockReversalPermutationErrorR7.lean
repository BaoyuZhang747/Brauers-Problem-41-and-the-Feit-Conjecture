import Feit.BlockReversalMatrixTransportR7
import Feit.PermutationMatrixAutomorphismsR7

/-! The discrepancy between two reversals, and the discrepancy between a
reversal and a paired generator, commute with the inverse Frobenius index.
Their actual permutation matrices are rational. Pointwise preservation of
weights gives literal membership in the algebraic block group over every
commutative algebra. No exact inversion of every index generator is assumed. -/

noncomputable section
namespace Feit.BlockReversalPermutationErrorR7
open Matrix MatrixPermutationConjugationR3 MatrixGraphFrobeniusR3
open GeneralLinearWeightCentralizerR6 WeightCentralizerSemilinearR6
open WeightCentralizerFrobeniusPowerR6 BlockReversalMatrixTransportR7
open PermutationMatrixAutomorphismsR7

variable (I : Type*)

theorem difference_commute (e r s : Equiv.Perm I)
    (hr : r*e*r⁻¹=e⁻¹) (hs : s*e*s⁻¹=e⁻¹) : Commute (r*s⁻¹) e⁻¹ := by
  have hsi : s⁻¹*e⁻¹=e*s⁻¹ := by
    rw [←hs]
    group
  change (r*s⁻¹)*e⁻¹=e⁻¹*(r*s⁻¹)
  calc
    _=r*(s⁻¹*e⁻¹) := by group
    _=r*(e*s⁻¹) := by rw [hsi]
    _=(r*e)*s⁻¹ := by group
    _=(e⁻¹*r)*s⁻¹ := by rw [permutation_intertwines I e r hr]
    _=_ := by group

theorem paired_error_commute (e r w : Equiv.Perm I)
    (hr : r*e*r⁻¹=e⁻¹) (hw : Commute w e) :
    Commute (w⁻¹*r*w⁻¹*r⁻¹) e⁻¹ := by
  have hh := hw.inv_left.map (MulAut.conj r).toMonoidHom
  change Commute (r*w⁻¹*r⁻¹) (r*e*r⁻¹) at hh
  rw [hr] at hh
  simpa only [mul_assoc] using hw.inv_left.inv_right.mul_left hh

variable [Fintype I] [DecidableEq I]

theorem permutation_mem_block (A : Type*) [CommRing A] (weight : I → ℤ)
    (u : Equiv.Perm I) (hu : ∀i,weight (u i)=weight i) :
    permutationUnit A u∈centralizer I weight A := by
  apply (mem_centralizer I weight A _).mpr
  intro i j hij
  change (permutationUnit A u).val i j=0
  rw [permutationUnit_apply]
  apply if_neg
  intro h
  have hh := hu (u.symm i)
  rw [Equiv.apply_symm_apply,h] at hh
  exact hij hh

theorem ambient_permutation_fixed (L : Type*) [Field L]
    (e u : Equiv.Perm I) (hu : Commute u e) (b : Bool) (f : L ≃+* L) :
    ambient I L e b f (permutationUnit L u)=permutationUnit L u := by
  have hh := (permutation_commute L e u hu.symm).eq
  cases b
  · change reindex I L e (coefficients f (permutationUnit L u))=_
    rw [coefficients_permutation,reindex_conjugation,hh]
    group
  · change reindex I L e (inverseTranspose (coefficients f (permutationUnit L u)))=_
    rw [coefficients_permutation,inverseTranspose_permutation,reindex_conjugation,hh]
    group

theorem difference_fixed (L : Type*) [Field L] (e r s : Equiv.Perm I)
    (hr : r*e*r⁻¹=e⁻¹) (hs : s*e*s⁻¹=e⁻¹) (b : Bool) (f : L ≃+* L) :
    ambient I L e⁻¹ b f (permutationUnit L (r*s⁻¹))=permutationUnit L (r*s⁻¹) :=
  ambient_permutation_fixed I L e⁻¹ (r*s⁻¹) (difference_commute I e r s hr hs) b f

theorem paired_error_fixed (L : Type*) [Field L] (e r w : Equiv.Perm I)
    (hr : r*e*r⁻¹=e⁻¹) (hw : Commute w e) (b : Bool) (f : L ≃+* L) :
    ambient I L e⁻¹ b f (permutationUnit L (w⁻¹*r*w⁻¹*r⁻¹))=
      permutationUnit L (w⁻¹*r*w⁻¹*r⁻¹) :=
  ambient_permutation_fixed I L e⁻¹ (w⁻¹*r*w⁻¹*r⁻¹)
    (paired_error_commute I e r w hr hw) b f

end Feit.BlockReversalPermutationErrorR7
