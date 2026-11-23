import Feit.TypeA4PairFourthMatrixConjugatorR23
import Feit.TypeA4PairCorrectedFixedFiniteR22

/-! The SAME corrected-fixed group has a faithful matrix realization over
the canonical prime fixed field. One actual fourth-field conjugator is used
for every group element. Its image is not identified with a prescribed
root-generated subgroup over the prime field. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPrimeFieldConjugateEmbeddingR23
open Matrix TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairCorrectedMatrixFrobeniusR21 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairFourthMatrixConjugatorR23 FourthFixedFieldFrobeniusR23
open FrobeniusFixedSubfieldR22 MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

theorem exists_prime_field_embedding (n : ℕ) :
    ∃ C : GeneralLinearGroup Index (fixedSubfield L p 4),
      coefficients (primeFrobenius L p) C =
        positiveLiftUnit (fixedSubfield L p 4) ^ n * C ∧
      ∃ rho : correctedFixed L p n →* GeneralLinearGroup Index (fixedSubfield L p 1),
        Function.Injective rho ∧ ∀ u : correctedFixed L p n,
          unitEmbedding (fixedSubfield L p 1).subtype (rho u) =
            (unitEmbedding (fixedSubfield L p 4).subtype C)⁻¹ * u.val.val *
              unitEmbedding (fixedSubfield L p 4).subtype C := by
  letI : Finite (fixedSubfield L p 1) := finite_fixedSubfield L p 1 (by decide)
  obtain ⟨C, hC, _, hSquare⟩ := exists_original_conjugator L p n
  let c : GeneralLinearGroup Index L := unitEmbedding (fixedSubfield L p 4).subtype C
  let f : correctedFixed L p n →* GeneralLinearGroup Index L :=
    (MulAut.conj c⁻¹).toMonoidHom.comp
      ((rootGenerated L).subtype.comp (correctedFixed L p n).subtype)
  have hf (u : correctedFixed L p n) : f u = c⁻¹ * u.val.val * c := by
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, Subgroup.subtype_apply]
  have hfixed (u : correctedFixed L p n) :
      coefficients (iterateFrobeniusEquiv L p 1) (f u) = f u := by
    rw [hf]
    change coefficients (iterateFrobeniusEquiv L p 1)
        ((unitEmbedding (fixedSubfield L p 4).subtype C)⁻¹ * u.val.val *
          unitEmbedding (fixedSubfield L p 4).subtype C) = _
    rw [hSquare]
    have hu := congrArg (fun z : rootGenerated L => z.val) u.property
    change (correctedRootFrobenius L p n u.val).val = u.val.val at hu
    rw [correctedRootFrobenius_val, correctedFrobenius_apply] at hu
    rw [hu]
  let ff : correctedFixed L p n →* fixedUnits (I := Index)
      (iterateFrobeniusEquiv L p 1) := f.codRestrict _ hfixed
  have hcard : Nat.card (fixedSubfield L p 1) = p ^ 1 :=
    card_fixedSubfield L p 1 (by decide)
  have hpower (x : L) : iterateFrobeniusEquiv L p 1 x =
      x ^ Nat.card (fixedSubfield L p 1) := by
    rw [iterateFrobeniusEquiv_def, hcard]
  let e : GeneralLinearGroup Index (fixedSubfield L p 1) ≃*
      fixedUnits (I := Index) (iterateFrobeniusEquiv L p 1) :=
    finiteGeneralLinearEquiv (fixedSubfield L p 1).subtype
      (iterateFrobeniusEquiv L p 1) hpower
  let rho : correctedFixed L p n →* GeneralLinearGroup Index (fixedSubfield L p 1) :=
    e.symm.toMonoidHom.comp ff
  have hvalue (u : correctedFixed L p n) :
      unitEmbedding (fixedSubfield L p 1).subtype (rho u) = c⁻¹ * u.val.val * c := by
    have h := congrArg Subtype.val (e.apply_symm_apply (ff u))
    exact h.trans (hf u)
  refine ⟨C, hC, rho, ?_, hvalue⟩
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  apply (MulAut.conj c⁻¹).injective
  change f u = f v
  rw [hf u, hf v]
  exact (hvalue u).symm.trans
    ((congrArg (unitEmbedding (fixedSubfield L p 1).subtype) h).trans (hvalue v))

end Feit.TypeA4PairPrimeFieldConjugateEmbeddingR23
