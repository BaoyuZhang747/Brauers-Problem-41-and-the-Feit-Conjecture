import Feit.TypeA4PairFourthFrobeniusRestrictionR23
import Feit.TypeA4PairFourthFieldDescentR23

/-! WORK: exact fixed-group realization over the canonical fourth-Frobenius
subfield of the SAME field. The finite carrier is the literal matrix comap;
no root-generated-over-subfield, Lang/conjugacy or split-E8 equality is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFourthFiniteRealizationR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairFiniteCoefficientFixedR22 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairFourthCoefficientBoundR23 TypeA4PairFourthFieldDescentR23
open TypeA4PairFourthFrobeniusRestrictionR23 FrobeniusFixedSubfieldR22
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

def finiteAction (n : ℕ) :
    MulAut (finiteMatrixSubgroup (fixedSubfield L p 4).subtype) :=
  MulAut.congr (coefficientDescent L p).symm (fourthAction L p n)

theorem finiteAction_coefficientDescent (n : ℕ)
    (v : finiteMatrixSubgroup (fixedSubfield L p 4).subtype) :
    (coefficientDescent L p (finiteAction L p n v)).val =
      correctedRootFrobenius L p n (coefficientDescent L p v).val := by
  change (coefficientDescent L p ((coefficientDescent L p).symm
    (fourthAction L p n (coefficientDescent L p v)))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem finiteAction_pow_four (n : ℕ) : finiteAction L p n ^ 4 = 1 := by
  change (MulAut.congr (coefficientDescent L p).symm (fourthAction L p n)) ^ 4 = 1
  rw [← map_pow, fourthAction_pow_four, map_one]

def finiteFixed (n : ℕ) :
    Subgroup (finiteMatrixSubgroup (fixedSubfield L p 4).subtype) :=
  (finiteAction L p n).toMonoidHom.eqLocus (MonoidHom.id _)

theorem finiteFixed_iff (n : ℕ)
    (v : finiteMatrixSubgroup (fixedSubfield L p 4).subtype) :
    v ∈ finiteFixed L p n ↔
      correctedRootFrobenius L p n (coefficientDescent L p v).val =
        (coefficientDescent L p v).val := by
  change finiteAction L p n v = v ↔ _
  constructor
  · intro h
    simpa only [finiteAction_coefficientDescent] using
      congrArg (fun w => (coefficientDescent L p w).val) h
  · intro h
    apply (coefficientDescent L p).injective
    apply Subtype.ext
    exact (finiteAction_coefficientDescent L p n v).trans h

theorem correctedEmbedding_coefficientDescent (n : ℕ) (u : correctedFixed L p n) :
    coefficientDescent L p (correctedEmbedding L p n u) =
      Subgroup.inclusion (correctedFixed_le_four L p n) u :=
  (coefficientDescent L p).apply_symm_apply _

def fixedEmbedding (n : ℕ) : correctedFixed L p n →* finiteFixed L p n where
  toFun u := ⟨correctedEmbedding L p n u, (finiteFixed_iff L p n _).mpr (by
    rw [correctedEmbedding_coefficientDescent]
    exact u.property)⟩
  map_one' := Subtype.ext (map_one (correctedEmbedding L p n))
  map_mul' u v := Subtype.ext (map_mul (correctedEmbedding L p n) u v)

theorem fixedEmbedding_bijective (n : ℕ) : Function.Bijective (fixedEmbedding L p n) := by
  constructor
  · intro u v h
    exact correctedEmbedding_injective L p n (congrArg Subtype.val h)
  · intro v
    let u : correctedFixed L p n := ⟨(coefficientDescent L p v.val).val,
      (finiteFixed_iff L p n v.val).mp v.property⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply (coefficientDescent L p).injective
    change coefficientDescent L p (correctedEmbedding L p n u) =
      coefficientDescent L p v.val
    rw [correctedEmbedding_coefficientDescent]
    rfl

def fixedEquiv (n : ℕ) : correctedFixed L p n ≃* finiteFixed L p n :=
  MulEquiv.ofBijective (fixedEmbedding L p n) (fixedEmbedding_bijective L p n)

theorem fixedEquiv_val (n : ℕ) (u : correctedFixed L p n) :
    (fixedEquiv L p n u).val = correctedEmbedding L p n u := rfl

theorem fixedEquiv_matrix (n : ℕ) (u : correctedFixed L p n) :
    (fixedEquiv L p n u).val.val.val.map (fixedSubfield L p 4).subtype =
      u.val.val.val := correctedEmbedding_matrix L p n u

theorem fixedEquiv_inverse (n : ℕ) (u : correctedFixed L p n) :
    (fixedEquiv L p n u).val.val.inv.map (fixedSubfield L p 4).subtype =
      u.val.val.inv := correctedEmbedding_inverse L p n u

end Feit.TypeA4PairFourthFiniteRealizationR23
