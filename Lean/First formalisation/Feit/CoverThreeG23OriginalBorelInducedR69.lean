import Feit.CoverThreeG23OriginalBorelInertiaR69
import Feit.InductionIrreducibility
import Mathlib.GroupTheory.Index

/-! The ordinary induced character of the SAME literal PSL2(13) Borel.
The subgroup order, index, Borel order and induced degree are deductions from
the checked six-square action and inertia. No cardinality, induced character
or degree outcome is an input. Periods and the cover-character join are later.
-/

noncomputable section
namespace Feit.CoverThreeG23OriginalBorelInducedR69

open CoverThreeG23OriginalBorelSquareActionR69
open CoverThreeG23OriginalBorelInertiaR69
open scoped BigOperators

attribute [local instance] CoverThreeG23OriginalBorelSquareActionR69.prime13

variable {Q : Type} [Group Q]

instance borelFinite (eQ : Q ≃* PSL13) : Finite (borel eQ) := by
  letI : Finite Q := Finite.of_equiv PSL13 eQ.symm.toEquiv
  infer_instance

theorem upper_card (eQ : Q ≃* PSL13) : Nat.card (upperRange eQ) = 13 := by
  calc
    Nat.card (upperRange eQ) = Nat.card (Multiplicative F13) :=
      Nat.card_congr (upperEquiv eQ).symm.toEquiv
    _ = Nat.card F13 := Nat.card_congr Multiplicative.toAdd
    _ = 13 := Nat.card_zmod 13

/-- Forward conjugation, in contrast to the inverse convention in induction. -/
def upperAction (eQ : Q ≃* PSL13) : borel eQ →* MulAut (upperRange eQ) :=
  MulAut.conjNormal

private theorem normalConjugation_eq (eQ : Q ≃* PSL13) (d : borel eQ) :
    NormalInductionCriterion.normalConjugation (upperRange eQ) d =
      (upperAction eQ d).symm := by
  apply MulEquiv.ext
  intro z
  apply Subtype.ext
  exact (MulAut.conjNormal_symm_apply d z).symm

theorem upperAction_ker (eQ : Q ≃* PSL13) :
    (upperAction eQ).ker = upperRange eQ := by
  ext d
  change upperAction eQ d = 1 ↔ d ∈ upperRange eQ
  rw [← conjugate_eq_iff eQ d]
  constructor
  · intro hd
    funext z
    rw [NormalInductionCriterion.conjugate_character, normalConjugation_eq, hd]
    rfl
  · intro h
    have hinv : (upperAction eQ d).symm = 1 := by
      apply MulEquiv.ext
      intro z
      apply upperCharacter_injective eQ
      have hz := congrFun h z
      rw [NormalInductionCriterion.conjugate_character, normalConjugation_eq] at hz
      exact hz
    exact congrArg (fun a : MulAut (upperRange eQ) => a.symm) hinv

/-- Evaluation is at additive one, not at the identity of the upper group. -/
private def actionScalar (eQ : Q ≃* PSL13) (r : (upperAction eQ).range) : F13 :=
  ((upperEquiv eQ).symm
    ((r : MulAut (upperRange eQ)) (upperEquiv eQ (Multiplicative.ofAdd 1)))).toAdd

private theorem actionScalar_spec (eQ : Q ≃* PSL13) (r : (upperAction eQ).range) :
    actionScalar eQ r ∈ squareMultipliers ∧
      ∀ x : F13, (r : MulAut (upperRange eQ)) (upperEquiv eQ (Multiplicative.ofAdd x)) =
        upperEquiv eQ (Multiplicative.ofAdd (actionScalar eQ r * x)) := by
  obtain ⟨d, hd⟩ := r.property
  obtain ⟨t, ht, hdt⟩ := borel_conjugates eQ d
  have he : ∀ x : F13,
      (r : MulAut (upperRange eQ)) (upperEquiv eQ (Multiplicative.ofAdd x)) =
        upperEquiv eQ (Multiplicative.ofAdd (t ^ 2 * x)) := by
    intro x
    rw [← hd]
    apply Subtype.ext
    exact hdt x
  have hs : actionScalar eQ r = t ^ 2 := by
    unfold actionScalar
    rw [he, MulEquiv.symm_apply_apply]
    simp only [_root_.toAdd_ofAdd, mul_one]
  constructor
  · rw [hs]
    exact (square_iff_mem (t ^ 2)).mp ⟨t, ht, rfl⟩
  · intro x
    rw [hs]
    exact he x

private def scalarMap (eQ : Q ≃* PSL13) :
    (upperAction eQ).range → {a : F13 // a ∈ squareMultipliers} :=
  fun r => ⟨actionScalar eQ r, (actionScalar_spec eQ r).1⟩

private theorem scalarMap_bijective (eQ : Q ≃* PSL13) :
    Function.Bijective (scalarMap eQ) := by
  constructor
  · intro r s hrs
    have hs : actionScalar eQ r = actionScalar eQ s :=
      congrArg Subtype.val hrs
    apply Subtype.ext
    apply MulEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := (upperEquiv eQ).surjective z
    change (r : MulAut (upperRange eQ))
        (upperEquiv eQ (Multiplicative.ofAdd x.toAdd)) =
      (s : MulAut (upperRange eQ))
        (upperEquiv eQ (Multiplicative.ofAdd x.toAdd))
    rw [(actionScalar_spec eQ r).2, (actionScalar_spec eQ s).2, hs]
  · intro a
    obtain ⟨d, hd⟩ := (multiplier_iff eQ a.val).mpr a.property
    let r : (upperAction eQ).range := ⟨upperAction eQ d, ⟨d, rfl⟩⟩
    refine ⟨r, Subtype.ext ?_⟩
    have he : (r : MulAut (upperRange eQ))
        (upperEquiv eQ (Multiplicative.ofAdd 1)) =
        upperEquiv eQ (Multiplicative.ofAdd (a.val * 1)) := by
      apply Subtype.ext
      exact hd 1
    change actionScalar eQ r = a.val
    unfold actionScalar
    rw [he, MulEquiv.symm_apply_apply]
    simp only [_root_.toAdd_ofAdd, mul_one]

theorem upperAction_range_card (eQ : Q ≃* PSL13) :
    Nat.card (upperAction eQ).range = 6 := by
  calc
    Nat.card (upperAction eQ).range =
        Nat.card {a : F13 // a ∈ squareMultipliers} :=
      Nat.card_congr (Equiv.ofBijective (scalarMap eQ) (scalarMap_bijective eQ))
    _ = squareMultipliers.card := Nat.card_eq_finsetCard squareMultipliers
    _ = 6 := squareMultipliers_card

theorem upper_index (eQ : Q ≃* PSL13) : (upperRange eQ).index = 6 := by
  calc
    (upperRange eQ).index = (upperAction eQ).ker.index := by rw [upperAction_ker]
    _ = Nat.card (upperAction eQ).range := Subgroup.index_ker (upperAction eQ)
    _ = 6 := upperAction_range_card eQ

theorem borel_card (eQ : Q ≃* PSL13) : Nat.card (borel eQ) = 78 := by
  have hc := Subgroup.card_mul_index (upperRange eQ)
  rw [upper_card eQ, upper_index eQ] at hc
  exact hc.symm

/-- The actual ordinary irreducible provided by the cached induction theorem. -/
def mu (eQ : Q ≃* PSL13) : OrdinaryIrreducibleCharacter (borel eQ) := by
  letI : Fintype (borel eQ) := Fintype.ofFinite (borel eQ)
  exact ordinaryInduced (upperRange eQ) (upperCharacter eQ)
    (outside_conjugate_separation eQ)

theorem mu_character (eQ : Q ≃* PSL13) :
    (mu eQ).character = inducedCharacterFunction (upperRange eQ)
      (upperCharacter eQ).character := by
  letI : Fintype (borel eQ) := Fintype.ofFinite (borel eQ)
  exact ordinaryInduced_character (upperRange eQ) (upperCharacter eQ)
    (outside_conjugate_separation eQ)

private theorem inductionSummand_one (eQ : Q ≃* PSL13) (d : borel eQ) :
    inductionSummand (upperRange eQ) (upperCharacter eQ).character 1 d = 1 := by
  classical
  unfold inductionSummand
  simp only [mul_one, inv_mul_cancel]
  rw [dif_pos (upperRange eQ).one_mem]
  change (upperCharacter eQ).character 1 = 1
  rw [OrdinaryIrreducibleCharacter.character_one, upperCharacter_degree]
  norm_num

theorem mu_degree (eQ : Q ≃* PSL13) : (mu eQ).degree = 6 := by
  classical
  have h := congrFun (mu_character eQ) 1
  rw [OrdinaryIrreducibleCharacter.character_one] at h
  have hv : inducedCharacterFunction (upperRange eQ)
      (upperCharacter eQ).character 1 = (6 : ℂ) := by
    letI : Fintype (borel eQ) := Fintype.ofFinite (borel eQ)
    unfold inducedCharacterFunction
    simp only [inductionSummand_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, upper_card eQ, borel_card eQ]
    norm_num
  exact_mod_cast h.trans hv

end Feit.CoverThreeG23OriginalBorelInducedR69
