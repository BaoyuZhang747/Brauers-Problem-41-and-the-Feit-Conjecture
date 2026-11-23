import Feit.ConductorWidthMonomialGroup
import Feit.ConductorWidthMonomialSigns
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Literal normal forms of the signed monomial group

The convention here is `P_b X^j D_s`: the coefficient at `a` is read
before the place permutation. The label multiplication and all signs in
the normal-form law are consequently proved in that convention.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable (m : ℕ) [NeZero m]

def cyclicAddChar : AddChar (ZMod m) (Coefficient m) :=
  AddChar.zmodChar m (ζ := cyclotomicRoot m) (by
    apply rootsOfUnity.coe_injective
    exact (cyclotomicRoot_primitive m).pow_eq_one)

@[simp] theorem cyclicAddChar_apply (j : ZMod m) :
    cyclicAddChar m j = cyclotomicRoot m ^ j.val := rfl

variable {S : Type*} [Group S] (signsHom : S →* (UnitIndex m →* QuadraticSigns))

private theorem regroup_factors {M : Type*} [CommMonoid M] (e d u v sc sa st : M) :
    (e * u * (sc * sa)) * (d * v * st) = (e * d * sc) * (u * v) * (sa * st) := by
  ac_rfl

def normalForm (ε : QuadraticSigns) (j : ZMod m) (s : S) (b : UnitIndex m) :
    Ambient m :=
  ⟨fun a => signInclusion m ε * cyclicAddChar m (j * (a : ZMod m)) *
    signInclusion m (signsHom s a), b⟩

theorem normalForm_mul (ε δ : QuadraticSigns) (j k : ZMod m)
    (s t : S) (b c : UnitIndex m) :
    normalForm m signsHom ε j s b * normalForm m signsHom δ k t c =
      normalForm m signsHom (ε * δ * signsHom s c) (j * (c : ZMod m) + k) (s * t) (b * c) := by
  apply PermutationWreathProduct.ext
  · funext a
    simp only [normalForm, PermutationWreathProduct.mul_left, regularAction_apply,
      Units.val_mul, mul_add, add_mul, AddChar.map_add_eq_mul, map_mul,
      MonoidHom.mul_apply]
    rw [mul_assoc j (c : ZMod m) (a : ZMod m)]
    exact regroup_factors _ _ _ _ _ _ _
  · rfl

@[simp] theorem normalForm_one : normalForm m signsHom 1 0 1 1 = 1 := by
  ext a <;> simp [normalForm, AddChar.map_zero_eq_one]

theorem normalForm_inv (ε : QuadraticSigns) (j : ZMod m) (s : S) (b : UnitIndex m) :
    (normalForm m signsHom ε j s b)⁻¹ =
      normalForm m signsHom (ε⁻¹ * signsHom s b) (-(j * (b⁻¹ : UnitIndex m))) s⁻¹ b⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [normalForm_mul]
  have he : (ε⁻¹ * signsHom s b) * ε * signsHom s⁻¹ b = 1 := by
    simp [mul_assoc, mul_left_comm]
  have hj : -(j * (b⁻¹ : UnitIndex m)) * (b : ZMod m) + j = 0 := by
    rw [neg_mul, mul_assoc, Units.inv_mul, mul_one, neg_add_cancel]
  rw [he, hj, inv_mul_cancel, inv_mul_cancel, normalForm_one]

/-- This finite normal-form set is an actual subgroup of the actual monomial
group. No normal form is postulated for the generators. -/
def normalFormSubgroup : Subgroup (Ambient m) where
  carrier := {x | ∃ ε j s b, x = normalForm m signsHom ε j s b}
  one_mem' := ⟨1, 0, 1, 1, (normalForm_one m signsHom).symm⟩
  mul_mem' := by
    rintro x y ⟨ε, j, s, b, rfl⟩ ⟨δ, k, t, c, rfl⟩
    exact ⟨ε * δ * signsHom s c, j * (c : ZMod m) + k, s * t, b * c,
      normalForm_mul m signsHom ε δ j k s t b c⟩
  inv_mem' := by
    rintro x ⟨ε, j, s, b, rfl⟩
    exact ⟨ε⁻¹ * signsHom s b, -(j * (b⁻¹ : UnitIndex m)), s⁻¹, b⁻¹,
      normalForm_inv m signsHom ε j s b⟩

/-- Every word in the manuscript generators has a signed normal form. -/
theorem signedGroup_le_normalFormSubgroup :
    signedGroup m (fun s a => signsHom s a) ≤ normalFormSubgroup m signsHom := by
  apply (Subgroup.closure_le _).mpr
  rintro x (rfl | rfl | ⟨s, rfl⟩ | ⟨b, rfl⟩)
  · refine ⟨1, 1, 1, 1, ?_⟩
    ext a <;> simp [normalForm, cyclotomicDiagonal, cyclicAddChar_apply]
  · refine ⟨rootsOfUnity.mkOfPowEq (-1 : ℂ) (by norm_num), 0, 1, 1, ?_⟩
    ext a
    · simp [normalForm, scalarMinus, signInclusion, AddChar.map_zero_eq_one]
    · rfl
  · refine ⟨1, 0, s, 1, ?_⟩
    ext a <;> simp [normalForm, signDiagonal, AddChar.map_zero_eq_one]
  · refine ⟨1, 0, 1, b, ?_⟩
    ext a <;> simp [normalForm, permutation, AddChar.map_zero_eq_one]

theorem signedGroup_exists_normalForm (x : signedGroup m (fun s a => signsHom s a)) :
    ∃ ε j s b, (x : Ambient m) = normalForm m signsHom ε j s b :=
  signedGroup_le_normalFormSubgroup m signsHom x.property

theorem cyclicAddChar_mul (j a : ZMod m) :
    cyclicAddChar m (j * a) = (cyclicAddChar m a) ^ j.val := by
  have h : j * a = j.val • a := by simp [nsmul_eq_mul]
  rw [h, AddChar.map_nsmul_eq_pow]

theorem normalForm_one_sign_eq (j : ZMod m) (s : S) (b : UnitIndex m) :
    normalForm m signsHom 1 j s b = permutation m b *
      cyclotomicDiagonal m ^ j.val * signDiagonal m (fun a => signsHom s a) := by
  have hp : cyclotomicDiagonal m ^ j.val =
      PermutationWreathProduct.baseEmbedding
        (fun a : UnitIndex m => (cyclotomicRoot m ^ (a : ZMod m).val) ^ j.val) := by
    exact (map_pow (PermutationWreathProduct.baseEmbedding
      (rho := regularAction (UnitIndex m)))
      (fun a : UnitIndex m => cyclotomicRoot m ^ (a : ZMod m).val) j.val).symm
  rw [hp]
  apply PermutationWreathProduct.ext
  · funext a
    simp only [normalForm, permutation, signDiagonal,
      PermutationWreathProduct.mul_left, PermutationWreathProduct.mul_right,
      PermutationWreathProduct.baseEmbedding_left, PermutationWreathProduct.baseEmbedding_right,
      PermutationWreathProduct.permutationEmbedding_left,
      PermutationWreathProduct.permutationEmbedding_right,
      map_one, Pi.one_apply, regularAction_apply, one_mul, mul_one]
    rw [cyclicAddChar_mul]
    rfl
  · simp [normalForm, permutation, signDiagonal]

/-- In particular, the nonzero-trace candidates at `j=1` and every original
code label really occur in the constructed finite group. -/
theorem normalForm_one_sign_mem (j : ZMod m) (s : S) (b : UnitIndex m) :
    normalForm m signsHom 1 j s b ∈ signedGroup m (fun s a => signsHom s a) := by
  rw [normalForm_one_sign_eq]
  exact (signedGroup m (fun s a => signsHom s a)).mul_mem
    ((signedGroup m (fun s a => signsHom s a)).mul_mem (permutation_mem m _ b)
      ((signedGroup m (fun s a => signsHom s a)).pow_mem (cyclotomicDiagonal_mem m _) _))
    (signDiagonal_mem m _ s)

theorem normalForm_character (ε : QuadraticSigns) (j : ZMod m) (s : S)
    (b : UnitIndex m) :
    (representation (regularAction (UnitIndex m)) (coefficient m)).character
      (normalForm m signsHom ε j s b) =
      if b = 1 then ∑ a : UnitIndex m,
        ((ε : ℂˣ) : ℂ) *
          ((coefficient m (cyclicAddChar m (j * (a : ZMod m))) : ℂˣ) : ℂ) *
          ((signsHom s a : ℂˣ) : ℂ)
      else 0 := by
  classical
  by_cases hb : b = 1
  · subst b
    rw [if_pos rfl]
    change (representation (regularAction (UnitIndex m)) (coefficient m)).character
      (PermutationWreathProduct.baseEmbedding _) = _
    rw [character_base]
    apply Finset.sum_congr rfl
    intro a _
    simp [coefficient, normalForm, signInclusion]
  · rw [if_neg hb]
    exact regular_character_eq_zero (coefficient m) _ hb

section CodeConstruction

variable {I : Type*} [Fintype I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
  (hpm : ∀ i, p i ∣ m) (B : Submodule Code.F₂ (I → Code.F₂))

/-- The literal group for the original binary code, using actual residue
reductions and actual quadratic characters. -/
def codeGroup : Subgroup (Ambient m) :=
  signedGroup m (fun s : Multiplicative B => codeSigns p hp hpm B s)

def codeRepresentation : Representation ℂ (codeGroup m p hp hpm B) (UnitIndex m → ℂ) :=
  signedRepresentation m (fun s : Multiplicative B => codeSigns p hp hpm B s)

theorem codeGroup_finite : Finite (codeGroup m p hp hpm B) := inferInstance

theorem codeRepresentation_faithful : Function.Injective (codeRepresentation m p hp hpm B) :=
  signedRepresentation_faithful m _

theorem codeRepresentation_irreducible :
    Representation.IsIrreducible (codeRepresentation m p hp hpm B) :=
  signedRepresentation_irreducible m _

theorem codeGroup_normalForm (x : codeGroup m p hp hpm B) :
    ∃ ε j s b, (x : Ambient m) = normalForm m (codeSigns p hp hpm B) ε j s b :=
  signedGroup_exists_normalForm m (codeSigns p hp hpm B) x

end CodeConstruction

end Feit.ConductorWidth.Monomial
