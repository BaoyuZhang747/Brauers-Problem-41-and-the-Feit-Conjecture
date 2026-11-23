import Feit.CenteredUnitaryCocharacterR3
import Feit.TwistedMatrixCayleyR3
import Feit.PolynomialCayleyFiltrationR3
import Feit.CenteredUnitaryFixedPointsR3

/-! Actual signed-unitary cocharacter and fixed-point coordinates for the
Kawanaka construction. The source finite unitary filtration is identified
with fixed points of the genuine ambient signed Frobenius in the polynomial
cocharacter filtration. The same constructed trace-one delta gives the
Frobenius-equivariant Cayley map. These are concrete matrix/polynomial
identifications; no algebraic-group category, GGGR or multiplicity assertion
is introduced as a hypothesis or claimed as a conclusion. -/

noncomputable section
namespace Feit.CenteredUnitaryKawanakaCoordinatesR3
open CenteredJordanSumR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open CenteredUnitaryFiltrationR2 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryFixedPointsR3 FiniteFieldFixedMatricesR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2
open IntegerWeightCocharacterR3 CocharacterPolynomialFiltrationR3
open AllCharacteristicCayleyR2
open scoped commutatorElement

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Reversal cancels inverse-transpose on the actual centered cocharacter. -/
theorem ambientFrobenius_cocharacter (t : Lˣ) :
    ambientFrobenius F K L hquad e lengths (cocharacter L (weights lengths) t) =
      cocharacter L (weights lengths) (Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv t) := by
  rw [ambientFrobenius, extendedHermitianUnit_eq_formUnit]
  exact CenteredUnitaryCocharacterR3.twisted_cocharacter lengths _ _ _ t

theorem ambientFrobenius_mem_filtration_iff (a : ℤ) (ha : 0 < a)
    (u : (SourceMatrix L lengths)ˣ) :
    ambientFrobenius F K L hquad e lengths u ∈ unitSubgroup L (weights lengths) a ha ↔
      u ∈ unitSubgroup L (weights lengths) a ha := by
  rw [ambientFrobenius, extendedHermitianUnit_eq_formUnit]
  exact CenteredUnitaryCocharacterR3.twisted_mem_unitSubgroup_iff lengths _ _ _ a ha u

theorem rational_parameter_fixed (t : Fˣ) :
    Units.mapEquiv (qFrobeniusEquiv F L).toMulEquiv
      (Units.map (algebraMap F L).toMonoidHom t) = Units.map (algebraMap F L).toMonoidHom t := by
  apply Units.ext
  change qFrobeniusEquiv F L (algebraMap F L t.val) = algebraMap F L t.val
  let : Fintype F := Fintype.ofFinite F
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic F L).commutes t.val

/-- The actual F-rational cocharacter homomorphism lands in the genuine
signed-Frobenius fixed group, without assuming a torus membership witness. -/
def rationalCocharacter : Fˣ →* ambientFixed F K L hquad e lengths :=
  ((cocharacter L (weights lengths)).comp
    (Units.map (algebraMap F L).toMonoidHom)).codRestrict _ (fun t => by
      change ambientFrobenius F K L hquad e lengths
        (cocharacter L (weights lengths) (Units.map (algebraMap F L).toMonoidHom t)) = _
      rw [ambientFrobenius_cocharacter, rational_parameter_fixed]
      rfl)

/-- The same rational cocharacter in the original finite signed unitary group. -/
def finiteRationalCocharacter : Fˣ →* unitarySubgroup F K hquad lengths :=
  (unitaryFixedEquiv F K L hquad e lengths).symm.toMonoidHom.comp
    (rationalCocharacter F K L hquad e lengths)

theorem finiteRationalCocharacter_embedding (t : Fˣ) :
    ((finiteRationalCocharacter F K L hquad e lengths t).val.val).map e =
      (cocharacter L (weights lengths) (Units.map (algebraMap F L).toMonoidHom t)).val := by
  have h := congrArg (fun u : ambientFixed F K L hquad e lengths => u.val.val)
    ((unitaryFixedEquiv F K L hquad e lengths).apply_symm_apply
      (rationalCocharacter F K L hquad e lengths t))
  exact h

/-- Exact fixed-point and cocharacter-order semantics for the ambient U_a. -/
theorem mem_ambientFilteredFixed_iff_polynomial (a : ℕ) (ha : 0 < (a : ℤ))
    (u : (SourceMatrix L lengths)ˣ) :
    u ∈ ambientFilteredFixed F K L hquad e lengths (a : ℤ) ha ↔
      ambientFrobenius F K L hquad e lengths u = u ∧
        HasPolynomialOrder L (weights lengths) a (u.val - 1) := by
  change (u ∈ ambientFixed F K L hquad e lengths ∧
    u ∈ unitSubgroup L (weights lengths) (a : ℤ) ha) ↔ _
  rw [mem_ambientFixed, CocharacterPolynomialFiltrationR3.mem_unitSubgroup_iff]

/-- Every actual fixed polynomial cocharacter point comes from one original
finite signed-unitary point; the converse uses its literal coefficient map. -/
theorem fixed_polynomial_iff_exists_finite (a : ℕ) (ha : 0 < (a : ℤ))
    (u : (SourceMatrix L lengths)ˣ) :
    (ambientFrobenius F K L hquad e lengths u = u ∧
      HasPolynomialOrder L (weights lengths) a (u.val - 1)) ↔
        ∃ v : unitaryFiltration F K hquad lengths (a : ℤ) ha,
          unitEmbedding e.toRingHom v.val = u := by
  rw [← mem_ambientFilteredFixed_iff_polynomial]
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := (filteredFixedEquiv F K L hquad e lengths (a : ℤ) ha).surjective ⟨u, hu⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, rfl⟩
    exact (unitEmbedding_mem_filtration_iff F K L hquad e lengths (a : ℤ) ha v.val).mpr v.property

def ambientLieFrobenius (x : SourceMatrix L lengths) : SourceMatrix L lengths :=
  TwistedMatrixCayleyR3.lieFrobenius (qFrobeniusEquiv F L)
    (extendedHermitianUnit F K hquad lengths e.toRingHom) x

theorem ambientLieFrobenius_mem_filtration_iff (a : ℤ) (x : SourceMatrix L lengths) :
    ambientLieFrobenius F K L hquad e lengths x ∈ filtration L (weights lengths) a ↔
      x ∈ filtration L (weights lengths) a := by
  unfold ambientLieFrobenius TwistedMatrixCayleyR3.lieFrobenius
  rw [extendedHermitianUnit_eq_formUnit]
  simp only [MatrixFrobeniusCayleyR2.lieFrobenius, MatrixFrobeniusCayleyR2.antiTranspose,
    mul_neg, neg_mul]
  change -CenteredUnitaryCocharacterR3.signedAdjoint lengths _ _ (qFrobeniusEquiv F L) x ∈ _ ↔ _
  rw [Submodule.neg_mem_iff, CenteredUnitaryCocharacterR3.signedAdjoint_mem_filtration_iff]

theorem embeddedDelta_trace :
    FiniteFieldFrobeniusCayleyR2.embeddedDelta F L K hquad e +
      qFrobeniusEquiv F L (FiniteFieldFrobeniusCayleyR2.embeddedDelta F L K hquad e) = 1 := by
  rw [qFrobeniusEquiv_apply]
  exact FiniteFieldFrobeniusCayleyR2.embeddedDelta_add_pow F L K hquad e

theorem embeddedDelta_period :
    qFrobeniusEquiv F L (qFrobeniusEquiv F L
      (FiniteFieldFrobeniusCayleyR2.embeddedDelta F L K hquad e)) =
        FiniteFieldFrobeniusCayleyR2.embeddedDelta F L K hquad e := by
  simpa only [qFrobeniusEquiv_apply, FiniteFieldFrobeniusCayleyR2.qFrobenius_apply] using
    FiniteFieldFrobeniusCayleyR2.embeddedDelta_frobenius_twice F L K hquad e

/-- The literal source Cayley map over the ambient field commutes with the
actual signed Frobenius, not only the unsigned inverse-transpose map. -/
theorem sourceCayley_ambientFrobenius (u : (SourceMatrix L lengths)ˣ)
    (hu : IsNilpotent (u.val - 1)) :
    FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e
        (ambientFrobenius F K L hquad e lengths u).val =
      ambientLieFrobenius F K L hquad e lengths
        (FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e u.val) := by
  simpa only [FiniteFieldFrobeniusCayleyR2.sourceCayley, qFrobeniusEquiv_apply,
    ambientFrobenius, ambientLieFrobenius] using
    TwistedMatrixCayleyR3.cayley_twisted (qFrobeniusEquiv F L)
      (extendedHermitianUnit F K hquad lengths e.toRingHom)
      (FiniteFieldFrobeniusCayleyR2.embeddedDelta F L K hquad e)
      (embeddedDelta_trace F K L hquad e) (embeddedDelta_period F K L hquad e) u hu

/-- Hence the same source map takes every actual fixed filtered point to
the corresponding fixed Lie-filtration point. -/
theorem sourceCayley_fixed_filtered (a : ℤ) (ha : 0 < a)
    (u : ambientFilteredFixed F K L hquad e lengths a ha) :
    let x := FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e u.val.val
    x ∈ filtration L (weights lengths) a ∧ ambientLieFrobenius F K L hquad e lengths x = x := by
  refine ⟨cayley_mem_filtration _ _
    (FiniteFieldFrobeniusCayleyR2.embeddedDelta_add_pow F L K hquad e)
    (weights lengths) a ha _ u.property.2, ?_⟩
  have h := sourceCayley_ambientFrobenius F K L hquad e lengths u.val
    (isNilpotent_of_positive_filtration (weights lengths) a ha _ u.property.2)
  have hfix : ambientFrobenius F K L hquad e lengths u.val = u.val := u.property.1
  rw [hfix] at h
  exact h.symm

omit [Algebra.IsAlgebraic F L] in
/-- The same source map satisfies K2 on the now-identified actual
cocharacter groups, with no separate error hypothesis. -/
theorem sourceCayley_product_error (a : ℤ) (ha : 0 < a)
    (u v : unitSubgroup L (weights lengths) a ha) :
    FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e (u * v).val.val -
      FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e u.val.val -
      FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e v.val.val ∈
        filtration L (weights lengths) (a + 1) :=
  WeightedCayleyKawanakaIdentitiesR3.product_error_next _ _
    (FiniteFieldFrobeniusCayleyR2.embeddedDelta_add_pow F L K hquad e)
    (weights lengths) a ha u.val v.val u.property v.property

omit [Algebra.IsAlgebraic F L] in
/-- K3 for the exact same map and groups, with coefficient1 in every characteristic. -/
theorem sourceCayley_commutator_error (a : ℤ) (ha : 0 < a)
    (u v : unitSubgroup L (weights lengths) a ha) :
    let C := FiniteFieldFrobeniusCayleyR2.sourceCayley F L K hquad e
    C (⁅u, v⁆).val.val - (C u.val.val * C v.val.val - C v.val.val * C u.val.val) ∈
      filtration L (weights lengths) (2 * a + 1) :=
  WeightedCayleyKawanakaIdentitiesR3.commutator_error_next _ _
    (FiniteFieldFrobeniusCayleyR2.embeddedDelta_add_pow F L K hquad e)
    (weights lengths) a ha u.val v.val u.property v.property

end Feit.CenteredUnitaryKawanakaCoordinatesR3
