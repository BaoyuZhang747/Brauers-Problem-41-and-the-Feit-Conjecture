import Feit.E7TorusFixedPointObstruction
import Feit.E7FiniteTorusObstruction

/-! Surjectivity of the explicit Frobenius obstruction over an algebraically
closed field. A root of u^(q-1)=-1 gives an actual source point z satisfying
F(z)-z=sign. Consequently the quotient of fixed target points by images of
fixed source points is the already proved sign kernel. It has order two in
odd characteristic. This does not identify any algebraic E7 group or its H1. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable (K : Type*) [Field K] [IsAlgClosed K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem frobenius_sign_difference_exists (n : ℕ) (hn : 0 < n) :
    ∃ z : ACharacterTorus K,
      fieldLiftDifference (iterateFrobenius K p n) z = signCharacterPoint K := by
  have hq : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hn)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K)
    (show 0 < p ^ n - 1 by omega)
  have hv0 : v ≠ 0 := by
    intro h
    have hh : (0 : K) = -1 := by simpa [h, Nat.ne_of_gt (show 0 < p ^ n - 1 by omega)] using hv
    exact neg_ne_zero.mpr one_ne_zero hh.symm
  let u : Kˣ := Units.mk0 v hv0
  have hu : u ^ (p ^ n - 1) = -1 := by apply Units.ext; exact hv
  have hpow : u ^ (p ^ n) / u = -1 := by
    have he : p ^ n = (p ^ n - 1) + 1 := by omega
    rw [he, pow_succ, hu, mul_div_cancel_right]
  let z : ACharacterTorus K := aPointOfCoordinates (fun _ : Fin 7 => Additive.ofMul u)
  have hz (i : Fin 7) : z (coordinateCharacter i.castSucc) = Additive.ofMul u := by
    simp [z, aPointOfCoordinates, coordinateCharacter_difference]
  refine ⟨z, characterPoint_ext (fun i => ?_)⟩
  change (characterFrobenius K p n z) (coordinateCharacter i.castSucc) -
    z (coordinateCharacter i.castSucc) = signCharacterPoint K (coordinateCharacter i.castSucc)
  rw [signCharacterPoint_coordinate]
  apply Additive.toMul.injective
  rw [toMul_sub, characterFrobenius_units, hz, toMul_ofMul]
  exact hpow

theorem frobenius_fixedPointObstruction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fixedPointObstruction (iterateFrobenius K p n)) := by
  intro c
  rcases (field_point_kernel_iff c.1).mp c.2 with hc | hc
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact Subtype.ext hc.symm
  · obtain ⟨z, hz⟩ := frobenius_sign_difference_exists K p n hn
    have hd : characterPointMap (fieldLiftDifference (iterateFrobenius K p n) z) = 0 := by
      rw [hz]
      exact signCharacterPoint_in_kernel K
    have hf : fieldPointMap (iterateFrobenius K p n) (characterPointMap z) =
        characterPointMap z := by
      rw [fieldLiftDifference_apply, map_sub, characterPointMap_natural] at hd
      exact sub_eq_zero.mp hd
    let t : characterFixedPoints (iterateFrobenius K p n) ECharacter :=
      ⟨characterPointMap z, hf⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    rw [fixedPointObstruction_eq_difference _ t z rfl]
    exact hz.trans hc.symm

/-- The quotient is formed from actual fixed points and the actual map image. -/
def frobeniusFixedQuotientKernelEquiv (n : ℕ) (hn : 0 < n) :
    characterFixedPoints (iterateFrobenius K p n) ECharacter ⧸
      (fixedCharacterPointMap (iterateFrobenius K p n)).range ≃+
        (characterPointMap (A := Additive Kˣ)).ker :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (fixedPointObstruction_kernel (iterateFrobenius K p n)).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective
        (fixedPointObstruction (iterateFrobenius K p n))
        (frobenius_fixedPointObstruction_surjective K p n hn))

theorem frobenius_fixed_quotient_card (n : ℕ) (hn : 0 < n) (h2 : (2 : K) ≠ 0) :
    Nat.card (characterFixedPoints (iterateFrobenius K p n) ECharacter ⧸
      (fixedCharacterPointMap (iterateFrobenius K p n)).range) = 2 := by
  rw [Nat.card_congr (frobeniusFixedQuotientKernelEquiv K p n hn).toEquiv]
  exact characterPointMap_kernel_card K h2

theorem frobenius_fixed_map_not_surjective (n : ℕ) (hn : 0 < n)
    (h2 : (2 : K) ≠ 0) :
    ¬Function.Surjective (fixedCharacterPointMap (iterateFrobenius K p n)) := by
  intro h
  have hc := frobenius_fixed_quotient_card K p n hn h2
  rw [AddMonoidHom.range_eq_top.mpr h] at hc
  simp at hc

end Feit.E7CoordinateLattice
