import Feit.ConductorWidthMonomialSigns
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Equiv

/-! # Actual CRT independence of the quadratic code signs

The prime-coordinate characters are separated by actual units modulo the
product, obtained from the Chinese remainder equivalence. Consequently the
binary code injects into the actual quadratic sign characters.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

variable {I : Type*} [Fintype I] (p : I → ℕ)
  (hcop : Pairwise (Nat.Coprime on p))

def unitCRT : (ZMod (∏ i, p i))ˣ ≃* (∀ i, (ZMod (p i))ˣ) :=
  (Units.mapEquiv (ZMod.prodEquivPi p hcop).toMulEquiv).trans MulEquiv.piUnits

@[simp] theorem unitCRT_apply (a : (ZMod (∏ i, p i))ˣ) (i : I) :
    unitCRT p hcop a i = reduceUnit (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) a := by
  apply Units.val_injective
  exact ZMod.prodEquivPi_apply p hcop (a : ZMod (∏ i, p i)) i

@[simp] theorem reduceUnit_unitCRT_symm (a : ∀ i, (ZMod (p i))ˣ) (i : I) :
    reduceUnit (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) ((unitCRT p hcop).symm a) =
      a i := by
  rw [← unitCRT_apply p hcop, MulEquiv.apply_symm_apply]

variable (hp : ∀ i, (p i).Prime)
  (B : Submodule Code.F₂ (I → Code.F₂))

/-- A unit that is arbitrary in one prime coordinate and one at every other
coordinate isolates the corresponding bit of the original codeword. -/
theorem codeSigns_at_single_coordinate [DecidableEq I] (s : Multiplicative B)
    (i : I) (a : (ZMod (p i))ˣ) :
    codeSigns p hp (fun j => Finset.dvd_prod_of_mem p (Finset.mem_univ j)) B s
      ((unitCRT p hcop).symm (Function.update 1 i a)) =
      (by
        letI : Fact (p i).Prime := ⟨hp i⟩
        exact quadraticUnitCharacter (p i) a) ^ ((s.toAdd : I → Code.F₂) i).val := by
  classical
  rw [codeSigns_apply]
  rw [Finset.prod_eq_single i]
  · simp [coordinateQuadraticCharacter, MonoidHom.comp_apply,
      reduceUnit_unitCRT_symm]
  · intro j _ hji
    simp [coordinateQuadraticCharacter, MonoidHom.comp_apply,
      reduceUnit_unitCRT_symm, Function.update_of_ne hji]
  · simp

include hcop in
theorem codeSigns_injective (hodd : ∀ i, p i ≠ 2) :
    Function.Injective
      (codeSigns p hp (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B) := by
  classical
  intro s t hst
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  letI : Fact (p i).Prime := ⟨hp i⟩
  obtain ⟨a, ha⟩ := quadraticUnitCharacter_exists_neg_one (p i) (hodd i)
  have hval := congrArg (fun f : (ZMod (∏ j, p j))ˣ →* QuadraticSigns =>
    ((f ((unitCRT p hcop).symm (Function.update 1 i a)) : ℂˣ) : ℂ)) hst
  rw [codeSigns_at_single_coordinate, codeSigns_at_single_coordinate] at hval
  simp only [rootsOfUnity.coe_pow, ha] at hval
  apply ZMod.val_injective 2
  have hs := ZMod.val_lt ((s.toAdd : I → Code.F₂) i)
  have ht := ZMod.val_lt ((t.toAdd : I → Code.F₂) i)
  rcases (show ((s.toAdd : I → Code.F₂) i).val = 0 ∨
    ((s.toAdd : I → Code.F₂) i).val = 1 by omega) with hs0 | hs1
  · rcases (show ((t.toAdd : I → Code.F₂) i).val = 0 ∨
      ((t.toAdd : I → Code.F₂) i).val = 1 by omega) with ht0 | ht1
    · omega
    · norm_num [hs0, ht1] at hval
  · rcases (show ((t.toAdd : I → Code.F₂) i).val = 0 ∨
      ((t.toAdd : I → Code.F₂) i).val = 1 by omega) with ht0 | ht1
    · norm_num [hs1, ht0] at hval
    · omega

end Feit.ConductorWidth.Monomial
