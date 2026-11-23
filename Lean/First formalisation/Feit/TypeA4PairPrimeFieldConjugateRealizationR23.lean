import Feit.TypeA4PairPrimeFieldConjugateEmbeddingR23

/-! Exact prime-field image of the SAME corrected-fixed group. The subgroup
is the literal conjugate of the original root-generated group, and its
Frobenius stability is derived. No normalization by the conjugator or
identification with a prescribed split prime-field group is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPrimeFieldConjugateRealizationR23
open Matrix TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairCorrectedMatrixFrobeniusR21 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairFourthMatrixConjugatorR23 FourthFixedFieldFrobeniusR23
open TypeA4PairPrimeFieldConjugateEmbeddingR23 TypeA4PairRootFieldEmbeddingR22
open FrobeniusFixedSubfieldR22 MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

def conjugatedRootGroup (C : GeneralLinearGroup Index (fixedSubfield L p 4)) :
    Subgroup (GeneralLinearGroup Index L) :=
  (rootGenerated L).map
    (MulAut.conj (unitEmbedding (fixedSubfield L p 4).subtype C)⁻¹).toMonoidHom

def primeConjugateGroup (C : GeneralLinearGroup Index (fixedSubfield L p 4)) :
    Subgroup (GeneralLinearGroup Index (fixedSubfield L p 1)) :=
  (conjugatedRootGroup L p C).comap (unitEmbedding (fixedSubfield L p 1).subtype)

theorem exists_prime_field_realization (n : ℕ) :
    ∃ C : GeneralLinearGroup Index (fixedSubfield L p 4),
      coefficients (primeFrobenius L p) C =
        positiveLiftUnit (fixedSubfield L p 4) ^ n * C ∧
      (conjugatedRootGroup L p C).map
          (coefficients (iterateFrobeniusEquiv L p 1)).toMonoidHom =
        conjugatedRootGroup L p C ∧
      ∃ e : correctedFixed L p n ≃* primeConjugateGroup L p C,
        ∀ u : correctedFixed L p n,
          unitEmbedding (fixedSubfield L p 1).subtype (e u).val =
            (unitEmbedding (fixedSubfield L p 4).subtype C)⁻¹ * u.val.val *
              unitEmbedding (fixedSubfield L p 4).subtype C := by
  letI : Finite (fixedSubfield L p 1) := finite_fixedSubfield L p 1 (by decide)
  obtain ⟨C, hC, rho, hinj, hvalue⟩ := exists_prime_field_embedding L p n
  let c : GeneralLinearGroup Index L := unitEmbedding (fixedSubfield L p 4).subtype C
  let j : MulAut (GeneralLinearGroup Index L) := MulAut.conj c⁻¹
  let F : MulAut (GeneralLinearGroup Index L) :=
    coefficients (iterateFrobeniusEquiv L p 1)
  let D : MulAut (rootGenerated L) := correctedRootFrobenius L p n
  have hc : F c = positiveLiftUnit L ^ n * c := by
    change coefficients (iterateFrobeniusEquiv L p 1)
        (unitEmbedding (fixedSubfield L p 4).subtype C) = _
    rw [embedded_coefficients, hC, map_mul, map_pow, unitEmbedding_positiveLiftUnit]
  have hj (x : GeneralLinearGroup Index L) : j x = c⁻¹ * x * c := by
    simp only [j, MulAut.conj_apply, inv_inv]
  have hinter (x : rootGenerated L) : F (j x.val) = j (D x).val := by
    rw [hj, hj]
    change coefficients (iterateFrobeniusEquiv L p 1) (c⁻¹ * x.val * c) =
      c⁻¹ * (correctedRootFrobenius L p n x).val * c
    rw [correctedRootFrobenius_val, correctedFrobenius_apply]
    exact ConstantFourthMatrixDescentR23.conjugation_square
      (positiveLiftUnit L ^ n) c (iterateFrobeniusEquiv L p 1) hc x.val
  have hstable : (conjugatedRootGroup L p C).map F.toMonoidHom =
      conjugatedRootGroup L p C := by
    change ((rootGenerated L).map j.toMonoidHom).map F.toMonoidHom =
      (rootGenerated L).map j.toMonoidHom
    apply le_antisymm
    · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(D ⟨x, hx⟩).val, (D ⟨x, hx⟩).property, (hinter ⟨x, hx⟩).symm⟩
    · rintro y ⟨x, hx, rfl⟩
      let z : rootGenerated L := D.symm ⟨x, hx⟩
      refine ⟨j z.val, ⟨z.val, z.property, rfl⟩, ?_⟩
      exact (hinter z).trans
        (congrArg (fun u : rootGenerated L => j u.val) (D.apply_symm_apply ⟨x, hx⟩))
  have hv (u : correctedFixed L p n) :
      unitEmbedding (fixedSubfield L p 1).subtype (rho u) = j u.val.val := by
    rw [hj]
    exact hvalue u
  have hmem (u : correctedFixed L p n) : rho u ∈ primeConjugateGroup L p C := by
    change unitEmbedding (fixedSubfield L p 1).subtype (rho u) ∈
      (rootGenerated L).map j.toMonoidHom
    exact ⟨u.val.val, u.val.property, (hv u).symm⟩
  let r : correctedFixed L p n →* primeConjugateGroup L p C :=
    rho.codRestrict _ hmem
  have hsurj : Function.Surjective r := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property
    change j x = unitEmbedding (fixedSubfield L p 1).subtype y.val at hxy
    have hpower (a : L) : iterateFrobeniusEquiv L p 1 a =
        a ^ Nat.card (fixedSubfield L p 1) := by
      rw [iterateFrobeniusEquiv_def, card_fixedSubfield L p 1 (by decide)]
    have hyfixed : F (unitEmbedding (fixedSubfield L p 1).subtype y.val) =
        unitEmbedding (fixedSubfield L p 1).subtype y.val :=
      (fixed_iff_exists_unit (fixedSubfield L p 1).subtype
        (iterateFrobeniusEquiv L p 1) hpower _).mpr ⟨y.val, rfl⟩
    have hfix : D ⟨x, hx⟩ = ⟨x, hx⟩ := by
      apply Subtype.ext
      apply j.injective
      exact (hinter ⟨x, hx⟩).symm.trans
        ((congrArg F hxy).trans (hyfixed.trans hxy.symm))
    let u : correctedFixed L p n := ⟨⟨x, hx⟩, hfix⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply unitEmbedding_injective (fixedSubfield L p 1).subtype
    exact (hv u).trans hxy
  let e : correctedFixed L p n ≃* primeConjugateGroup L p C :=
    MulEquiv.ofBijective r ⟨fun u v h => hinj (congrArg Subtype.val h), hsurj⟩
  exact ⟨C, hC, hstable, e, hvalue⟩

end Feit.TypeA4PairPrimeFieldConjugateRealizationR23
