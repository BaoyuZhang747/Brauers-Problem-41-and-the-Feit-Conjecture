import Feit.MultialphabetNormalizedBaseChangeR3

/-! A weight-preserving permutation of the actual outer alphabets carries
the normalized Hall--Littlewood basis to the literal reindexed basis. Both
the local shapes and the signed normalization are preserved by reindexing. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetPermutationR6
open MvPolynomial MultialphabetHallLittlewoodBasisR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetNormalizedBaseChangeR3
open MultialphabetExponentCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (n N : ℕ) (e : Equiv.Perm O) (he : ∀ o, w (e o) = w o)

def patternMap (k : Patterns w N) : Patterns w N :=
  ⟨fun o => k.val (e.symm o), by
    rw [← Equiv.sum_comp e (fun o => w o * (k.val (e.symm o)).val)]
    simpa only [Equiv.symm_apply_apply, he] using k.property⟩

def indexMap (i : Index w n N) : Index w n N :=
  ⟨patternMap w N e he i.1, fun o => i.2 (e.symm o)⟩

theorem indexMap_inverse (i : Index w n N) :
    indexMap w n N e.symm (fun o => by simpa only [Equiv.apply_symm_apply] using
      (he (e.symm o)).symm) (indexMap w n N e he i) = i := by
  rcases i with ⟨k,i⟩
  apply Sigma.ext
  · apply Subtype.ext
    funext o
    exact congrArg k.val (e.symm_apply_apply o)
  · apply Function.hfunext rfl
    intro a b hab
    have hab' : a = b := eq_of_heq hab
    subst b
    change HEq (i (e.symm (e a))) (i a)
    exact congr_arg_heq i (e.symm_apply_apply a)

def indexEquiv : Equiv.Perm (Index w n N) where
  toFun := indexMap w n N e he
  invFun := indexMap w n N e.symm (fun o => by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm o)).symm)
  left_inv := indexMap_inverse w n N e he
  right_inv i := by
    simpa only [Equiv.symm_symm] using indexMap_inverse w n N e.symm
      (fun o => by simpa only [Equiv.apply_symm_apply] using (he (e.symm o)).symm) i

omit [DecidableEq O] in
@[simp] theorem indexMap_labels (i : Index w n N) (o : O) :
    labels w n N (indexMap w n N e he i) (e o) = labels w n N i o := by
  change labels w n N i (e.symm (e o)) = labels w n N i o
  rw [Equiv.symm_apply_apply]

omit [DecidableEq O] in
theorem normalizingScalar_indexMap (Q : ℚ) (i : Index w n N) :
    CharacteristicBasisNormalizationR3.normalizingScalar w Q
      (labels w n N (indexMap w n N e he i)) =
    CharacteristicBasisNormalizationR3.normalizingScalar w Q (labels w n N i) := by
  unfold CharacteristicBasisNormalizationR3.normalizingScalar
    CharacteristicBasisNormalizationR3.weightedStatistic
  congr 2
  rw [← Equiv.sum_comp e]
  simp only [he, indexMap_labels]

variable {R : Type*} [CommRing R]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (f : ℚ →+* R) (hw : ∀ o, 0 < w o) (Q : ℚ) (hQ : Q ≠ 0)

def outerMap : MvPolynomial (O × Fin n) R →ₐ[R] MvPolynomial (O × Fin n) R :=
  rename (fun v => (e v.1,v.2))

theorem outerMap_basis (i : Index w n N) :
    outerMap n e (normalizedBasis h hb f w n N hw Q hQ i).val =
      (normalizedBasis h hb f w n N hw Q hQ (indexMap w n N e he i)).val := by
  rw [normalizedBasis_val, normalizedBasis_val, normalizingScalar_indexMap]
  rw [map_smul, map_prod]
  congr 1
  conv_rhs => rw [← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro o _
  simp only [outerMap, rename_rename, Function.comp_def, indexMap, he]
  exact congrArg (fun a => rename (fun j => (e o,j))
    (MvPolynomial.map (f.comp
      (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q^w o)⁻¹))
      (HallLittlewoodIntegralBasisInputR3.polynomial h (i.2 a))))
        (e.symm_apply_apply o).symm

theorem outerMap_expansion (p : space R w n N) :
    outerMap n e p.val =
      (∑ i : Index w n N, (normalizedBasis h hb f w n N hw Q hQ).repr p i •
        normalizedBasis h hb f w n N hw Q hQ (indexMap w n N e he i) :
          space R w n N).val := by
  have hh := congrArg (fun p : space R w n N => outerMap n e p.val)
    ((normalizedBasis h hb f w n N hw Q hQ).sum_repr p)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    outerMap_basis w n N e he h hb f hw Q hQ] using hh.symm

def permute : space R w n N →ₗ[R] space R w n N where
  toFun p := ⟨outerMap n e p.val, by
    rw [outerMap_expansion w n N e he h hb f hw Q hQ p]
    exact (∑ i : Index w n N, (normalizedBasis h hb f w n N hw Q hQ).repr p i •
      normalizedBasis h hb f w n N hw Q hQ (indexMap w n N e he i) :
        space R w n N).property⟩
  map_add' p q := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a p := by apply Subtype.ext; exact map_smul _ _ _

theorem coefficients_permute (p : space R w n N) (i : Index w n N) :
    (normalizedBasis h hb f w n N hw Q hQ).repr
      (permute w n N e he h hb f hw Q hQ p) (indexMap w n N e he i) =
    (normalizedBasis h hb f w n N hw Q hQ).repr p i := by
  have hh : permute w n N e he h hb f hw Q hQ p =
      ∑ j : Index w n N, (normalizedBasis h hb f w n N hw Q hQ).repr p
        ((indexEquiv w n N e he).symm j) • normalizedBasis h hb f w n N hw Q hQ j := by
    apply Subtype.ext
    change outerMap n e p.val = _
    rw [outerMap_expansion w n N e he h hb f hw Q hQ]
    congr 1
    have heq := Equiv.sum_comp (indexEquiv w n N e he)
      (fun j : Index w n N => (normalizedBasis h hb f w n N hw Q hQ).repr p
        ((indexEquiv w n N e he).symm j) • normalizedBasis h hb f w n N hw Q hQ j)
    simp only [Equiv.symm_apply_apply] at heq
    exact heq
  rw [hh]
  have hh' := congrFun ((normalizedBasis h hb f w n N hw Q hQ).repr_sum_self
    (fun j => (normalizedBasis h hb f w n N hw Q hQ).repr p
      ((indexEquiv w n N e he).symm j))) (indexEquiv w n N e he i)
  simp only [Equiv.symm_apply_apply] at hh'
  exact hh'

end Feit.MultialphabetPermutationR6
