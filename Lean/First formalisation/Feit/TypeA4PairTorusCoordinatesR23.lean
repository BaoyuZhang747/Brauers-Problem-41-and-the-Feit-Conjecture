import Feit.TypeA4PairTorusGenerationR21
import Feit.TypeA4PairQuarterTurnTorusInversionR22
import Mathlib.FieldTheory.Finite.Basic

/-! Coordinates and finite cardinality of the SAME matrix torus. The original
integral root basis supplies the inverse character, and the already faithful
torus hom identifies its actual range. No torus or cardinality comparison is
assumed; this does not construct global Carter or BN data. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeA4PairTorusCoordinatesR23
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairTorusMatricesR21
open TypeA4PairFundamentalTorusR21 TypeA4PairTorusGenerationR21
open TypeA4PairQuarterTurnTorusInversionR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def characterOfCoordinates (c : Fin 8 → kˣ) : glued →+ Additive kˣ :=
  ∑ i : Fin 8, fundamentalPoint k i (c i)

theorem characterOfCoordinates_basis (c : Fin 8 → kˣ) (j : Fin 8) :
    (characterOfCoordinates k c (rootBasis j)).toMul = c j := by
  have h (i : Fin 8) : fundamentalPoint k i (c i) (rootBasis j) =
      if i = j then Additive.ofMul (c j) else 0 := by
    apply Additive.toMul.injective
    by_cases hij : i = j
    · subst i
      simp [fundamentalPoint_basis]
    · simp [fundamentalPoint_basis, hij, Ne.symm hij]
  have he : characterOfCoordinates k c (rootBasis j) = Additive.ofMul (c j) := by
    change (∑ i : Fin 8, fundamentalPoint k i (c i)) (rootBasis j) = _
    rw [AddMonoidHom.finsetSum_apply]
    simp only [h]
    simp
  exact congrArg Additive.toMul he

def characterCoordinates : Multiplicative (glued →+ Additive kˣ) ≃* (Fin 8 → kˣ) where
  toFun t i := (t.toAdd (rootBasis i)).toMul
  invFun c := Multiplicative.ofAdd (characterOfCoordinates k c)
  left_inv t := by
    apply Multiplicative.toAdd.injective
    exact (torusCharacter_eq_sum_fundamental k t.toAdd).symm
  right_inv c := by
    funext i
    exact characterOfCoordinates_basis k c i
  map_mul' _ _ := rfl

def matrixCoordinates : matrixTorus k ≃* (Fin 8 → kˣ) :=
  (MonoidHom.ofInjective (torusHom_injective k)).symm.trans (characterCoordinates k)

theorem matrixCoordinates_torus (t : glued →+ Additive kˣ) (i : Fin 8) :
    matrixCoordinates k ⟨torusUnit k t, ⟨Multiplicative.ofAdd t, rfl⟩⟩ i =
      (t (rootBasis i)).toMul := by
  change characterCoordinates k
    ((MonoidHom.ofInjective (torusHom_injective k)).symm
      ((MonoidHom.ofInjective (torusHom_injective k)) (Multiplicative.ofAdd t))) i = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem matrixTorus_card : Nat.card (matrixTorus k) = Nat.card kˣ ^ 8 := by
  rw [Nat.card_congr (matrixCoordinates k).toEquiv, Nat.card_fun, Nat.card_fin]

end Feit.TypeA4PairTorusCoordinatesR23

namespace Feit.TypeA4PairTorusCoordinatesR23
open TypeA4PairQuarterTurnTorusInversionR22

variable (k : Type*) [Field k]

theorem matrixTorus_card_field : Nat.card (matrixTorus k) = (Nat.card k - 1) ^ 8 := by
  rw [matrixTorus_card, Nat.card_units]

theorem matrixTorus_card_coprime [Finite k] (p : ℕ) [CharP k p] :
    Nat.Coprime p (Nat.card (matrixTorus k)) := by
  letI := Fintype.ofFinite k
  obtain ⟨n, _hp, hn⟩ := FiniteField.card k p
  have hd : p ∣ Nat.card k := by
    rw [Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self p (Nat.ne_of_gt n.pos)
  have hc : Nat.Coprime (Nat.card k) (Nat.card k - 1) :=
    (Nat.coprime_self_sub_right (Nat.card_pos (α := k))).2 (by simp)
  rw [matrixTorus_card_field]
  exact (Nat.coprime_pow_right_iff (by decide : 0 < 8) _ _).2 (hc.of_dvd_left hd)

end Feit.TypeA4PairTorusCoordinatesR23
