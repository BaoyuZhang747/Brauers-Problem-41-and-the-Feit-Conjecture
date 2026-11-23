import Feit.CoverThreeG23OriginalBorelSquareActionR69
import Feit.FiniteAdditiveCharacterFieldR2
import Feit.LinearCharacters
import Feit.NormalInductionCriterion

/-! The standard linear character on the literal upper subgroup of the SAME
PSL2(13) Borel. Normality and exact inertia are original deductions from the
accepted square action. No character-inertia or irreducibility outcome is an
input. Induced degree, value sums, periods and the cover attachment are later.
-/

noncomputable section
namespace Feit.CoverThreeG23OriginalBorelInertiaR69

open Matrix CoverThreeG23OriginalBorelSquareActionR69
open scoped MatrixGroups

attribute [local instance] CoverThreeG23OriginalBorelSquareActionR69.prime13

def lambda13 : Multiplicative F13 →* ℂˣ :=
  FiniteAdditiveCharacterFieldR2.linearCharacter 13
    (LinearMap.id : F13 →ₗ[F13] F13)

@[simp] theorem lambda13_value (x : Multiplicative F13) :
    (lambda13 x : ℂ) = FiniteAdditiveCharacterFieldR2.root 13 ^ x.toAdd.val := by
  simp only [lambda13, FiniteAdditiveCharacterFieldR2.linearCharacter_apply,
    FiniteAdditiveCharacterFieldR2.character_apply, LinearMap.id_apply,
    FiniteAdditiveCharacterFieldR2.primeCharacter_apply]

theorem lambda13_injective : Function.Injective lambda13 := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective 13
  apply (FiniteAdditiveCharacterFieldR2.root_primitive 13).pow_inj
    (ZMod.val_lt x.toAdd) (ZMod.val_lt y.toAdd)
  simpa only [lambda13_value] using congrArg (fun z : ℂˣ => (z : ℂ)) h

variable {Q : Type} [Group Q]

def upperRange (eQ : Q ≃* PSL13) : Subgroup (borel eQ) :=
  (unipotent eQ).range

def upperEquiv (eQ : Q ≃* PSL13) : Multiplicative F13 ≃* upperRange eQ :=
  MulEquiv.ofBijective (unipotent eQ).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (unipotent_injective eQ),
      MonoidHom.rangeRestrict_surjective (unipotent eQ)⟩

@[simp] theorem upperEquiv_val (eQ : Q ≃* PSL13) (x : Multiplicative F13) :
    (upperEquiv eQ x : borel eQ) = unipotent eQ x := rfl

instance upperRange_normal (eQ : Q ≃* PSL13) : (upperRange eQ).Normal where
  conj_mem z hz d := by
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨t, ht, hd⟩ := borel_conjugates eQ d
    refine ⟨Multiplicative.ofAdd (t ^ 2 * x.toAdd), ?_⟩
    simpa only [_root_.ofAdd_toAdd] using (hd x.toAdd).symm

def upperLinear (eQ : Q ≃* PSL13) : upperRange eQ →* ℂˣ :=
  lambda13.comp (upperEquiv eQ).symm.toMonoidHom

@[simp] theorem upperLinear_value (eQ : Q ≃* PSL13) (x : Multiplicative F13) :
    upperLinear eQ (upperEquiv eQ x) = lambda13 x := by
  change lambda13 ((upperEquiv eQ).symm (upperEquiv eQ x)) = lambda13 x
  rw [MulEquiv.symm_apply_apply]

theorem upperLinear_injective (eQ : Q ≃* PSL13) :
    Function.Injective (upperLinear eQ) :=
  lambda13_injective.comp (upperEquiv eQ).symm.injective

def upperCharacter (eQ : Q ≃* PSL13) : OrdinaryIrreducibleCharacter (upperRange eQ) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter (upperLinear eQ)

@[simp] theorem upperCharacter_degree (eQ : Q ≃* PSL13) :
    (upperCharacter eQ).degree = 1 := rfl

@[simp] theorem upperCharacter_value (eQ : Q ≃* PSL13) (x : Multiplicative F13) :
    (upperCharacter eQ).character (upperEquiv eQ x) =
      FiniteAdditiveCharacterFieldR2.root 13 ^ x.toAdd.val := by
  rw [upperCharacter, OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    upperLinear_value, lambda13_value]

theorem upperCharacter_injective (eQ : Q ≃* PSL13) :
    Function.Injective (upperCharacter eQ).character := by
  intro x y h
  apply upperLinear_injective eQ
  apply Units.ext
  simpa only [upperCharacter,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using h

private theorem diagonal_eq_one_of_square (eQ : Q ≃* PSL13)
    (t : F13) (ht : t ≠ 0) (hsq : t ^ 2 = 1) :
    diagonalElement eQ t ht = 1 := by
  have hinv : t⁻¹ = t := by
    calc
      t⁻¹ = t⁻¹ * (t * t) := by rw [← pow_two, hsq, mul_one]
      _ = t := by rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have hc : SL2BruhatCoordinatesR19.diagonal t ht ∈ Subgroup.center SL13 := by
    apply SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨t, by simpa using hsq, ?_⟩
    rw [SL2BruhatCoordinatesR19.diagonal_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar, Matrix.diagonal, hinv]
  have hq : quotientMap (SL2BruhatCoordinatesR19.diagonal t ht) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hc
  apply Subtype.ext
  change eQ.symm (quotientMap (SL2BruhatCoordinatesR19.diagonal t ht)) = (1 : Q)
  rw [hq, map_one]

private theorem centralizes_one_mem (eQ : Q ≃* PSL13) (d : borel eQ)
    (hd : d * unipotent eQ (Multiplicative.ofAdd 1) * d⁻¹ =
      unipotent eQ (Multiplicative.ofAdd 1)) : d ∈ upperRange eQ := by
  obtain ⟨t, ht, y, rfl⟩ := borel_factorization eQ d
  have hy : unipotent eQ (Multiplicative.ofAdd y) *
      unipotent eQ (Multiplicative.ofAdd 1) *
      (unipotent eQ (Multiplicative.ofAdd y))⁻¹ =
        unipotent eQ (Multiplicative.ofAdd 1) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    exact mul_inv_cancel_comm _ _
  have ha : (diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd y)) *
      unipotent eQ (Multiplicative.ofAdd 1) *
      (diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd y))⁻¹ =
        unipotent eQ (Multiplicative.ofAdd (t ^ 2 * 1)) := by
    calc
      _ = diagonalElement eQ t ht *
          (unipotent eQ (Multiplicative.ofAdd y) *
            unipotent eQ (Multiplicative.ofAdd 1) *
            (unipotent eQ (Multiplicative.ofAdd y))⁻¹) *
          (diagonalElement eQ t ht)⁻¹ := by
            simp only [_root_.mul_inv_rev, mul_assoc]
      _ = _ := by rw [hy]; exact diagonal_conjugates eQ t ht 1
  have hu := unipotent_injective eQ (ha.symm.trans hd)
  have hsq : t ^ 2 = 1 := by
    simpa only [_root_.toAdd_ofAdd, mul_one] using congrArg Multiplicative.toAdd hu
  rw [diagonal_eq_one_of_square eQ t ht hsq, one_mul]
  exact ⟨Multiplicative.ofAdd y, rfl⟩

/-- The source conjugation convention is d⁻¹*u*d. The inertia is the actual U. -/
theorem conjugate_eq_iff (eQ : Q ≃* PSL13) (d : borel eQ) :
    (NormalInductionCriterion.conjugate (upperRange eQ) (upperCharacter eQ) d).character =
      (upperCharacter eQ).character ↔ d ∈ upperRange eQ := by
  constructor
  · intro h
    let a := upperEquiv eQ (Multiplicative.ofAdd (1 : F13))
    have he : (upperCharacter eQ).character
        (NormalInductionCriterion.normalConjugation (upperRange eQ) d a) =
          (upperCharacter eQ).character a := congrFun h a
    have hn := upperCharacter_injective eQ he
    have hback : d⁻¹ * unipotent eQ (Multiplicative.ofAdd 1) * d =
        unipotent eQ (Multiplicative.ofAdd 1) :=
      congrArg (fun z : upperRange eQ => (z : borel eQ)) hn
    apply centralizes_one_mem eQ d
    calc
      _ = d * (d⁻¹ * unipotent eQ (Multiplicative.ofAdd 1) * d) * d⁻¹ := by
        rw [hback]
      _ = _ := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · intro hd
    let dU : upperRange eQ := ⟨d, hd⟩
    funext z
    change (upperCharacter eQ).character (dU⁻¹ * z * dU) =
      (upperCharacter eQ).character z
    simpa only [inv_inv] using (upperCharacter eQ).character_conj z dU⁻¹

theorem outside_conjugate_separation (eQ : Q ≃* PSL13) :
    ∀ d : borel eQ, d ∉ upperRange eQ →
      (NormalInductionCriterion.conjugate (upperRange eQ) (upperCharacter eQ) d).character ≠
        (upperCharacter eQ).character := by
  intro d hd he
  exact hd ((conjugate_eq_iff eQ d).mp he)

end Feit.CoverThreeG23OriginalBorelInertiaR69
