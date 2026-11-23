import Feit.SL8SignFixedObstruction

/-! An explicit diagonal witness makes the actual SL8 sign-quotient
fixed-point obstruction surjective. Thus its fixed subgroup modulo the
actual image of SL8(k) is the literal square-one unit group of k. This
constructs the A7 quotient group only, not an embedding into E7. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice
open Matrix
open CentralQuotientFixedObstruction

variable (k : Type*) [Field k] [Fintype k]

theorem sl8FieldMap_neg_one {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    SpecialLinearGroup.map (n := Fin 8) f (-1) = -1 := by
  apply SpecialLinearGroup.ext
  intro i j
  change f (-(1 : Matrix (Fin 8) (Fin 8) K) i j) =
    -(1 : Matrix (Fin 8) (Fin 8) L) i j
  simp [Matrix.one_apply]

theorem finiteSL8Projection_kernel : (finiteSL8Projection k).ker = sl8Signs k := by
  have hi : Function.Injective (SpecialLinearGroup.map (n := Fin 8)
      (algebraMap k (AlgebraicClosure k))) := by
    intro g h he
    apply (finiteSpecialLinearEquiv k (Fin 8)).injective
    exact Subtype.ext he
  ext g
  change finiteSL8Projection k g = 1 ↔ g = 1 ∨ g = -1
  constructor
  · intro hg
    have hq : QuotientGroup.mk' (sl8Signs (AlgebraicClosure k))
        (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) g) = 1 :=
      congrArg Subtype.val hg
    rcases (QuotientGroup.eq_one_iff _).mp hq with h | h
    · exact Or.inl (hi (h.trans (map_one _).symm))
    · exact Or.inr (hi (h.trans (sl8FieldMap_neg_one _).symm))
  · rintro (rfl | rfl)
    · exact map_one _
    · apply Subtype.ext
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Or.inr (sl8FieldMap_neg_one _)

/-- The finite central quotient identifies with the image subgroup, rather
than with all fixed points of the quotient over the algebraic closure. -/
def finiteSL8QuotientImageEquiv : SL8SignQuotient k ≃* (finiteSL8Projection k).range :=
  (QuotientGroup.quotientMulEquivOfEq (finiteSL8Projection_kernel k).symm).trans
    (QuotientGroup.quotientKerEquivRange (finiteSL8Projection k))

theorem closure_character_sign_witness :
    ∃ z : ACharacterTorus (AlgebraicClosure k),
      fieldLiftDifference (finiteFieldClosureFrobenius k) z = signCharacterPoint (AlgebraicClosure k) := by
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' k
  letI : CharP k p := hp
  letI : Fact p.Prime := ⟨hprime⟩
  rw [finiteFieldClosureFrobenius_eq_iterate k p n hcard]
  exact frobenius_sign_difference_exists (AlgebraicClosure k) p n n.pos

theorem sl8_sign_difference_witness :
    ∃ g : SpecialLinearGroup (Fin 8) (AlgebraicClosure k),
      specialLinearClosureFrobenius k (Fin 8) g * g⁻¹ = -1 := by
  obtain ⟨z, hz⟩ := closure_character_sign_witness k
  let d := characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)
  refine ⟨d.1, ?_⟩
  have hd : diagonalFieldMap (finiteFieldClosureFrobenius k) d * d⁻¹ =
      characterDiagonalEquiv (AlgebraicClosure k)
        (Multiplicative.ofAdd (fieldPointMap (finiteFieldClosureFrobenius k) z - z)) := by
    change diagonalFieldMap (finiteFieldClosureFrobenius k)
      (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z)) *
        (characterDiagonalEquiv (AlgebraicClosure k) (Multiplicative.ofAdd z))⁻¹ = _
    rw [characterDiagonalEquiv_natural, ← map_inv, ← map_mul]
    rfl
  calc
    specialLinearClosureFrobenius k (Fin 8) d.1 * d.1⁻¹ =
        (diagonalFieldMap (finiteFieldClosureFrobenius k) d * d⁻¹).1 := rfl
    _ = (characterDiagonalEquiv (AlgebraicClosure k)
        (Multiplicative.ofAdd (fieldPointMap (finiteFieldClosureFrobenius k) z - z))).1 :=
      congrArg Subtype.val hd
    _ = (characterDiagonalEquiv (AlgebraicClosure k)
        (Multiplicative.ofAdd (signCharacterPoint (AlgebraicClosure k)))).1 :=
      congrArg (fun t => (characterDiagonalEquiv (AlgebraicClosure k)
        (Multiplicative.ofAdd t)).1) hz
    _ = -1 := characterDiagonalEquiv_sign (AlgebraicClosure k)

theorem sl8SignObstruction_surjective : Function.Surjective (sl8SignObstruction k) := by
  intro c
  rcases c.2 with hc | hc
  · refine ⟨1, ?_⟩
    rw [map_one]
    exact Subtype.ext hc.symm
  · obtain ⟨g, hg⟩ := sl8_sign_difference_witness k
    have hq : QuotientGroup.mk' (sl8Signs (AlgebraicClosure k))
        (specialLinearClosureFrobenius k (Fin 8) g * g⁻¹) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [hg]
      exact Or.inr rfl
    rw [map_mul, map_inv] at hq
    have hf : sl8QuotientFrobenius k
        (QuotientGroup.mk' (sl8Signs (AlgebraicClosure k)) g) =
          QuotientGroup.mk' (sl8Signs (AlgebraicClosure k)) g :=
      mul_inv_eq_one.mp hq
    let t : sl8QuotientFixed k :=
      ⟨QuotientGroup.mk' (sl8Signs (AlgebraicClosure k)) g, hf⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    rw [sl8SignObstruction_representative k t g rfl]
    exact hg.trans hc.symm

theorem sl8MuTwoObstruction_surjective : Function.Surjective (sl8MuTwoObstruction k) :=
  (sl8SignsBaseMuTwoEquiv k).surjective.comp (sl8SignObstruction_surjective k)

def sl8FixedCokernelMuTwoEquiv :
    sl8QuotientFixed k ⧸ (finiteSL8Projection k).range ≃* muTwoUnits k :=
  (QuotientGroup.quotientMulEquivOfEq (sl8MuTwoObstruction_kernel k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (sl8MuTwoObstruction k)
      (sl8MuTwoObstruction_surjective k))

theorem sl8_fixed_cokernel_card (h2 : (2 : k) ≠ 0) :
    Nat.card (sl8QuotientFixed k ⧸ (finiteSL8Projection k).range) = 2 := by
  rw [Nat.card_congr (sl8FixedCokernelMuTwoEquiv k).toEquiv,
    ← Nat.card_congr (Additive.toMul : Additive (muTwoUnits k) ≃ muTwoUnits k),
    ← Nat.card_congr (kernelMuTwoEquiv k).toEquiv]
  exact characterPointMap_kernel_card k h2

theorem finiteSL8Projection_index_two (h2 : (2 : k) ≠ 0) :
    (finiteSL8Projection k).range.index = 2 :=
  sl8_fixed_cokernel_card k h2

theorem finiteSL8Projection_not_surjective (h2 : (2 : k) ≠ 0) :
    ¬Function.Surjective (finiteSL8Projection k) := by
  intro hs
  have hi := finiteSL8Projection_index_two k h2
  rw [MonoidHom.range_eq_top.mpr hs] at hi
  simp at hi

end Feit.E7CoordinateLattice
