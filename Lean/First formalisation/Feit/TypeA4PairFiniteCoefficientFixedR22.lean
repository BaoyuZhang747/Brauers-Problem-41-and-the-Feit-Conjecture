import Feit.TypeA4PairRootGeneratedCoefficientsR21
import Feit.FiniteFieldFixedMatricesR3

/-! Finite-field descent for the SAME root-generated matrix subgroup under
coefficient Frobenius. The finite-side subgroup is the comap of that actual
subgroup along the coefficient embedding. No equality with the subgroup
generated over the finite field, corrected-action descent or finite E8
identification is assumed or asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFiniteCoefficientFixedR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 MatrixGraphFrobeniusR3
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Finite E] [Field L]

def finiteMatrixSubgroup (e : E →+* L) : Subgroup (Matrix Index Index E)ˣ :=
  (rootGenerated L).comap (unitEmbedding e)

variable (L) (p : ℕ) [ExpChar L p] [PerfectRing L p]

def coefficientFixed (f : ℕ) : Subgroup (rootGenerated L) :=
  (coefficientAut L (iterateFrobeniusEquiv L p f)).toMonoidHom.eqLocus
    (MonoidHom.id _)

variable {L} (e : E →+* L) (f : ℕ) (hq : Nat.card E = p ^ f)

include hq in
theorem frobenius_eq_card (x : L) :
    iterateFrobeniusEquiv L p f x = x ^ Nat.card E := by
  rw [iterateFrobeniusEquiv_def, hq]

def fixedEmbedding : finiteMatrixSubgroup e →* coefficientFixed L p f where
  toFun v := ⟨⟨unitEmbedding e v.val, v.property⟩, by
    apply Subtype.ext
    exact (fixed_iff_exists_unit e (iterateFrobeniusEquiv L p f)
      (frobenius_eq_card p f hq) _).mpr ⟨v.val, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one (unitEmbedding e)
  map_mul' v w := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (unitEmbedding e) v.val w.val

theorem fixedEmbedding_injective : Function.Injective (fixedEmbedding p e f hq) := by
  intro u v h
  apply Subtype.ext
  exact unitEmbedding_injective e
    (congrArg (fun x : coefficientFixed L p f => x.val.val) h)

theorem fixedEmbedding_surjective : Function.Surjective (fixedEmbedding p e f hq) := by
  intro u
  have hu : coefficients (iterateFrobeniusEquiv L p f) u.val.val = u.val.val :=
    congrArg Subtype.val u.property
  obtain ⟨v, hv⟩ := (finiteGeneralLinearEquiv (I := Index) e
    (iterateFrobeniusEquiv L p f) (frobenius_eq_card p f hq)).surjective ⟨u.val.val, hu⟩
  have hv' : unitEmbedding e v = u.val.val := congrArg Subtype.val hv
  have hm : v ∈ finiteMatrixSubgroup e := by
    change unitEmbedding e v ∈ rootGenerated L
    rw [hv']
    exact u.val.property
  refine ⟨⟨v, hm⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hv'

def finiteFixedEquiv : finiteMatrixSubgroup e ≃* coefficientFixed L p f :=
  MulEquiv.ofBijective (fixedEmbedding p e f hq)
    ⟨fixedEmbedding_injective p e f hq, fixedEmbedding_surjective p e f hq⟩

theorem finiteFixedEquiv_val (v : finiteMatrixSubgroup e) :
    (finiteFixedEquiv p e f hq v).val.val.val = v.val.val.map e := rfl

theorem finiteFixedEquiv_inv (v : finiteMatrixSubgroup e) :
    (finiteFixedEquiv p e f hq v).val.val.inv = v.val.inv.map e := rfl

include e hq in
theorem finite_coefficientFixed : Finite (coefficientFixed L p f) := by
  apply Finite.of_injective
    (fun u : coefficientFixed L p f => ((finiteFixedEquiv p e f hq).symm u).val.val)
  intro u v h
  apply (finiteFixedEquiv p e f hq).symm.injective
  apply Subtype.ext
  exact Units.ext h

end Feit.TypeA4PairFiniteCoefficientFixedR22
