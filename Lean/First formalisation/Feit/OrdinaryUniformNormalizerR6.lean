import Feit.WeightedUnipotentNoncentralR3
import Feit.CenteredUnitaryNoncentralR3
import Feit.StandardUnitaryStaircaseIsotypicR3
import Feit.SourceLinearStaircaseIsotypicR3

/-! Properness of the literal positive-weight normalizer by opposite actual
transvections. Conjugation forces a forbidden diagonal entry. No perfectness,
simple-quotient classification or properness premise is required. The same
calculation applies to the original signed unitary form in every characteristic
before transport through its exact standard-SU isometry. -/

noncomputable section
namespace Feit.OrdinaryUniformNormalizerR6
open WeightedUnipotentSpecialLinearR2 WeightedMatrixFiltrationR2
open CenteredJordanSumR2

section Matrix
variable {K n G : Type*} [Field K] [Fintype n] [DecidableEq n] [Group G]

theorem normalizer_lt_top_of_transvections (R : G →* (Matrix n n K)ˣ)
    (U : Subgroup G) (hdiag : ∀ v ∈ U, ∀ i, (R v).val i i = 1)
    (i j : n) (hne : i ≠ j) (c d : K) (hc : c ≠ 0) (hd : d ≠ 0)
    (u g : G) (hu : u ∈ U)
    (huval : (R u).val = 1 + Matrix.single i j c)
    (hgval : (R g).val = 1 + Matrix.single j i d) :
    Subgroup.normalizer (U : Set G) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  let hnormal : U.Normal := Subgroup.normalizer_eq_top_iff.mp htop
  let v := g * u * g⁻¹
  have hv : v ∈ U := hnormal.conj_mem u hu g
  have he : (R g).val * (R u).val = (R v).val * (R g).val := by
    have he : g * u = v * g := by dsimp [v]; group
    simpa only [map_mul, Units.val_mul] using
      congrArg (fun x : G => (R x).val) he
  have he' := congrArg (fun M : Matrix n n K => M j j) he
  rw [huval, hgval] at he'
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne hne,
    Matrix.single_apply_of_col_ne _ _ hne,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hne.symm,
    hdiag v hv j, add_zero, zero_add] at he'
  have hz : d * c = 0 := by linear_combination he'
  exact mul_ne_zero hd hc hz
end Matrix

section Linear
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem linear_normalizer_lt_top (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (i j : n) (hij : a ≤ w i - w j) :
    Subgroup.normalizer
      (specialLinearSubgroup (K := K) w a ha : Set (Matrix.SpecialLinearGroup n K)) < ⊤ := by
  have hne : i ≠ j := by intro h; subst j; simp only [sub_self] at hij; omega
  apply normalizer_lt_top_of_transvections Matrix.SpecialLinearGroup.toGL
    (specialLinearSubgroup w a ha) _ i j hne (1 : K) 1 one_ne_zero one_ne_zero
    (Matrix.SpecialLinearGroup.transvection hne 1)
    (Matrix.SpecialLinearGroup.transvection hne.symm 1)
    (WeightedUnipotentNoncentralR3.transvection_mem w a ha i j hij hne 1) rfl rfl
  rintro _ ⟨v, rfl⟩ l
  have hv := v.property l l (by simpa using ha)
  change v.val.val l l = 1
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] using hv

theorem linear_centered_normalizer_lt_top {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2)
    (s : S) (hs : 2 ≤ lengths s) :
    Subgroup.normalizer (specialLinearSubgroup (K := K) (weights lengths) a ha :
      Set (Matrix.SpecialLinearGroup (Index lengths) K)) < ⊤ := by
  apply linear_normalizer_lt_top (weights lengths) a ha
    (⟨s, ⟨0, by omega⟩⟩ : Index lengths) (⟨s, ⟨1, by omega⟩⟩ : Index lengths)
  dsimp [weights, CenteredJordanStringsR2.weight]
  omega
end Linear

section Unitary
open CenteredUnitaryTransvectionsR3 CenteredUnitaryNoncentralR3
open CenteredStringHermitianR2 CenteredUnitaryFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem unitary_normalizer_lt_top (a : ℤ) (ha : 0 < a)
    (i j : Index lengths) (hrev : reversal lengths i = j)
    (hij : a ≤ weights lengths i - weights lengths j) :
    Subgroup.normalizer (specialUnitaryFiltration F K hquad lengths a ha :
      Set (specialUnitarySubgroup F K hquad lengths)) < ⊤ := by
  have hne : i ≠ j := by
    intro h
    have hh : a ≤ 0 := by simpa only [h, sub_self] using hij
    omega
  have hrev' : reversal lengths j = i := by rw [← hrev, reversal_involutive]
  apply normalizer_lt_top_of_transvections (specialUnitarySubgroup F K hquad lengths).subtype
    (specialUnitaryFiltration F K hquad lengths a ha) _ i j hne
    (transvectionCoefficient F K hquad lengths i) (transvectionCoefficient F K hquad lengths j)
    (transvectionCoefficient_ne_zero F K hquad lengths i)
    (transvectionCoefficient_ne_zero F K hquad lengths j)
    (transvection F K hquad lengths i j hne hrev)
    (transvection F K hquad lengths j i hne.symm hrev')
    (CenteredUnitaryNoncentralR3.transvection_mem F K hquad lengths a ha i j hne hrev hij)
    rfl rfl
  rintro _ ⟨v, rfl⟩ l
  have hv := v.property.2 l l (by simpa using ha)
  change v.val.val l l = 1
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] using hv

theorem unitary_centered_normalizer_lt_top (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2)
    (s : S) (hs : 2 ≤ lengths s) :
    Subgroup.normalizer (specialUnitaryFiltration F K hquad lengths a ha :
      Set (specialUnitarySubgroup F K hquad lengths)) < ⊤ := by
  let i : Index lengths := ⟨s, ⟨0, by omega⟩⟩
  apply unitary_normalizer_lt_top F K hquad lengths a ha i (reversal lengths i) rfl
  rw [weights_reversal]
  dsimp [i, weights, CenteredJordanStringsR2.weight]
  omega
end Unitary

end Feit.OrdinaryUniformNormalizerR6
