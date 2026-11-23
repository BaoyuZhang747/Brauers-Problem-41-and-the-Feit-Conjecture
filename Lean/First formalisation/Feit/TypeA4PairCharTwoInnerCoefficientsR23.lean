import Feit.TypeA4PairOddInnerCoefficientsR23
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Characteristic-two rigidity on the SAME root-generated matrix group.
The actual columns give a trace polynomial after an involution cancels the
ordinary strings. No root count, trace premise or finite-group comparison
is supplied. The possible central implementer remains unrestricted. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeA4PairCharTwoInnerCoefficientsR23
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairRankOneStringsR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairRootColumnsR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairLoweringColumnsR21
open TypeA4PairSignedWeylActionR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootCoefficientActionR21 TypeA4PairRootGeneratedCoefficientsR21
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k] [CharP k 2]

theorem pairing_one_sum (i : Fin 8) (t : k) :
    (∑ r : Root, if pairingHom (basisRoot i).val r.val = 1 then t else 0) = 0 := by
  let f : Root → Root := fun r => negative (reflectionPerm (basisRoot i) r)
  have hp (r : Root) (hr : pairingHom (basisRoot i).val r.val = 1) :
      pairingHom (basisRoot i).val (f r).val = 1 := by
    rw [show (f r).val = -(reflectionPerm (basisRoot i) r).val from negative_val _,
      map_neg, pairing_reflection, hr]
    norm_num
  have hv (r : Root) (hr : pairingHom (basisRoot i).val r.val = 1) :
      (f r).val = (basisRoot i).val - r.val := by
    rw [show (f r).val = -(reflectionPerm (basisRoot i) r).val from negative_val _]
    change -(r.val - pairingHom (basisRoot i).val r.val • (basisRoot i).val) = _
    rw [hr, one_zsmul]
    abel
  have hs : (∑ r ∈ Finset.univ.filter
      (fun r : Root => pairingHom (basisRoot i).val r.val = 1), t) = 0 := by
    apply Finset.sum_involution (fun r _ => f r)
    · intro r hr
      exact CharTwo.add_self_eq_zero t
    · intro r hr _
      intro he
      have hr' := (Finset.mem_filter.mp hr).2
      apply root_not_double r (basisRoot i)
      have he' := (hv r hr').symm.trans (congrArg Subtype.val he)
      exact (sub_eq_iff_eq_add.mp he')
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp r (Finset.mem_filter.mp hr).2⟩
    · intro r hr
      apply Subtype.ext
      rw [hv _ (hp r (Finset.mem_filter.mp hr).2), hv r (Finset.mem_filter.mp hr).2]
      abel
  simpa only [Finset.sum_filter] using hs

theorem root_apply (i : Fin 8) (t : k) (v : Index → k) :
    (rootHom k i (Multiplicative.ofAdd t)).val.mulVecLin v =
      v + t • (raisingK k i).mulVecLin v + t ^ 2 • (dividedSquareK k i).mulVecLin v := by
  rw [rootHom_val]
  simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem opposite_one_apply (i : Fin 8) (v : Index → k) :
    (oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val.mulVecLin v =
      v + (loweringK k i).mulVecLin v + (dividedLoweringK k i).mulVecLin v := by
  rw [oppositeRootHom_val]
  simp only [one_pow, one_smul, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec]

theorem diagonal_column (M : Matrix Index Index k) (a : Index) :
    (M.mulVecLin (Pi.single a 1)) a = M a a := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem product_cartan_diagonal (i j : Fin 8) (t : k) :
    (rootHom k i (Multiplicative.ofAdd t) *
      oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val (.inl j) (.inl j) = 1 := by
  rw [← diagonal_column k
    (rootHom k i (Multiplicative.ofAdd t) *
      oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val (.inl j)]
  change ((rootHom k i (Multiplicative.ofAdd t) *
    oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val.mulVecLin (cartanVector k j)) _ = 1
  rw [Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
    opposite_one_apply, lowering_cartan, dividedLowering_cartan, add_zero, map_add, map_zsmul,
    root_apply, raising_cartan, dividedSquare_cartan, smul_zero, add_zero,
    root_apply, raising_negative, dividedSquare_negative]
  by_cases h : j = i
  · subst j
    have hdiag : |CartanMatrix.E₈ i i| = (2 : ℤ) := by fin_cases i <;> decide
    simp [cartanVector, rootVector, Pi.single_apply, hdiag, two_zsmul,
      CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]
  · simp [cartanVector, rootVector, Pi.single_apply, h]

theorem product_root_diagonal (i : Fin 8) (r : Root) (t : k) :
    (rootHom k i (Multiplicative.ofAdd t) *
      oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val (.inr r) (.inr r) =
      1 + (if r = basisRoot i then t ^ 2 else 0) +
        (if pairingHom (basisRoot i).val r.val = 1 then t else 0) := by
  rw [← diagonal_column k
    (rootHom k i (Multiplicative.ofAdd t) *
      oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val (.inr r)]
  change ((rootHom k i (Multiplicative.ofAdd t) *
    oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val.mulVecLin (rootVector k r)) _ = _
  rw [Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  by_cases hr : r = basisRoot i
  · subst r
    rw [opposite_one_apply, lowering_positive, dividedLowering_positive,
      map_add, map_add, root_apply, raising_positive, dividedSquare_positive,
      root_apply, raising_own_cartan, dividedSquare_cartan,
      root_apply, raising_negative, dividedSquare_negative]
    simp [cartanVector, rootVector, Pi.single_apply, negative_ne, root_pairing_self,
      smul_add, two_zsmul, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]
  by_cases hn : r = negative (basisRoot i)
  · subst r
    rw [opposite_one_apply, lowering_negative, dividedLowering_negative, add_zero, add_zero,
      root_apply, raising_negative, dividedSquare_negative]
    have hp : pairingHom (basisRoot i).val (negative (basisRoot i)).val = -2 :=
      (pairing_neg_two_iff _ _).mpr rfl
    simp [cartanVector, rootVector, Pi.single_apply, hr, Ne.symm hr, hp]
  have hlow := dividedLowering_root_zero k i r hr
  have hhigh := dividedSquare_root_zero k i r hn
  rcases pairing_cases (basisRoot i) r with hp | hp | hp | hp | hp
  · exact False.elim (hn ((pairing_neg_two_iff _ _).mp hp))
  · have hne : reflectionPerm (basisRoot i) r ≠ r := by
      intro he
      have h := pairing_reflection (basisRoot i) r
      rw [he, hp] at h
      norm_num at h
    rw [opposite_one_apply, lowering_root_zero k i r hr (by omega), hlow, add_zero, add_zero,
      root_apply, raising_root_add k i r hp, hhigh, smul_zero, add_zero,
      ← reflection_of_pairing_neg_one _ _ hp]
    simp [rootVector, Pi.single_apply, hr, hp, hne, hne.symm]
  · rw [opposite_one_apply, lowering_root_zero k i r hr (by omega), hlow, add_zero, add_zero,
      root_apply, raising_root_zero k i r hn (by omega), hhigh, smul_zero, add_zero, smul_zero, add_zero]
    simp [rootVector, Pi.single_apply, hr, hp]
  · have hpr : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) r).val = -1 := by
      rw [pairing_reflection, hp]
    have hnr : reflectionPerm (basisRoot i) r ≠ negative (basisRoot i) := by
      intro he
      have h := (pairing_neg_two_iff _ _).mpr he
      omega
    have hne : reflectionPerm (basisRoot i) r ≠ r := by
      intro he
      rw [he, hp] at hpr
      norm_num at hpr
    rw [opposite_one_apply, lowering_root_reflection k i r hp, hlow, add_zero, map_add,
      root_apply, raising_root_zero k i r hn (by omega), hhigh, smul_zero, add_zero, smul_zero, add_zero,
      root_apply, raising_root_add k i _ hpr,
      dividedSquare_root_zero k i _ hnr, smul_zero, add_zero,
      ← reflection_of_pairing_neg_one _ _ hpr, reflection_twice]
    simp [rootVector, Pi.single_apply, hr, hp, hne, hne.symm]
  · exact False.elim (hr ((pairing_two_iff _ _).mp hp))

theorem trace_root_opposite (i : Fin 8) (t : k) :
    Matrix.trace (rootHom k i (Multiplicative.ofAdd t) *
      oppositeRootHom k i (Multiplicative.ofAdd (1 : k))).val =
      Matrix.trace (1 : Matrix Index Index k) + t ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    product_cartan_diagonal, product_root_diagonal, Finset.sum_add_distrib]
  rw [pairing_one_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, add_zero, Matrix.one_apply,
    if_pos rfl]
  abel

theorem eq_refl_of_inner (σ : k ≃+* k) (g : rootGenerated k)
    (hinner : coefficientAut k σ = MulAut.conj g) : σ = RingEquiv.refl k := by
  apply RingEquiv.ext
  intro t
  let u : rootGenerated k :=
    ⟨rootHom k 0 (Multiplicative.ofAdd t) *
      oppositeRootHom k 0 (Multiplicative.ofAdd (1 : k)),
      (rootGenerated k).mul_mem (rootHom_mem k 0 t) (oppositeRootHom_mem k 0 1)⟩
  have h := congrArg (fun f : MulAut (rootGenerated k) =>
    (f u : (Matrix Index Index k)ˣ)) hinner
  change coefficients σ (rootHom k 0 (Multiplicative.ofAdd t) *
    oppositeRootHom k 0 (Multiplicative.ofAdd (1 : k))) =
    (g : (Matrix Index Index k)ˣ) * (u : (Matrix Index Index k)ˣ) *
      (g : (Matrix Index Index k)ˣ)⁻¹ at h
  rw [map_mul, coefficients_rootHom, TypeA4PairMatrixFrobeniusR21.coefficients_oppositeRootHom, map_one] at h
  have ht := congrArg (fun v : (Matrix Index Index k)ˣ => Matrix.trace v.val) h
  simp only [Units.val_mul, Matrix.trace_units_conj] at ht
  change Matrix.trace (rootHom k 0 (Multiplicative.ofAdd (σ t)) *
    oppositeRootHom k 0 (Multiplicative.ofAdd (1 : k))).val =
    Matrix.trace (rootHom k 0 (Multiplicative.ofAdd t) *
      oppositeRootHom k 0 (Multiplicative.ofAdd (1 : k))).val at ht
  rw [trace_root_opposite, trace_root_opposite] at ht
  exact CharTwo.sq_injective (add_left_cancel ht)

end Feit.TypeA4PairCharTwoInnerCoefficientsR23
