import Feit.TypeADiagonalSLMapR8

/-! The actual determinant-one diagonal torus is a closed subgroup scheme of
the represented equality-weight SL centralizer. Every class in the character
lattice has a nonnegative coordinate representative, so the actual diagonal
matrix coordinates generate its coordinate ring. No maximality or projective
ambient recognition is used. -/
noncomputable section
open scoped BigOperators Classical
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeADiagonalSLClosedImmersionR12
open TypeADiagonalLatticesR8 TypeABlockRootDatumR8
open TypeADiagonalTorusRepresentationR8 TypeADiagonalSLMapR8
open SpecialLinearCentralizerCoordinateR6 GeneralLinearCentralizerCoordinateR6

universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

/-- Adding one common integer to the exponents does not change their class. -/
theorem exists_nonnegative_representative (x : Character I) :
    ∃ b : I → ℕ, classOf I (fun i => (b i : ℤ)) = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant I).range x
  let c : ℕ := ∑ i, (a i).natAbs
  have hc (i : I) : 0 ≤ a i + (c : ℤ) := by
    have hi : (a i).natAbs ≤ c :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (a j).natAbs) (Finset.mem_univ i)
    have hi' : ((a i).natAbs : ℤ) ≤ (c : ℤ) := by exact_mod_cast hi
    have hn : -a i ≤ ((a i).natAbs : ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -a i))
    omega
  refine ⟨fun i => (a i + (c : ℤ)).toNat, ?_⟩
  have hb : (fun i => ((a i + (c : ℤ)).toNat : ℤ)) = a + constant I (c : ℤ) := by
    funext i
    change ((a i + (c : ℤ)).toNat : ℤ) = a i + (c : ℤ)
    exact Int.toNat_of_nonneg (hc i)
  have hz : classOf I (constant I (c : ℤ)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨(c : ℤ), rfl⟩
  rw [hb, map_add, hz, add_zero]
  rfl

variable (K : Type u) [Field K] (w : I → ℤ)

theorem coordinate_monomial_mem_range (i : I) :
    (AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1 :
      SpecialCoordinateRing I K) ∈ (diagonalPullback K I w).range := by
  apply (AlgHom.mem_range _).mpr
  refine ⟨specialQuotient K I w (quotientMap K I w
    (GeneralLinearCoordinateAlgebraR6.entry K I i i)), ?_⟩
  simpa only [Matrix.diagonal_apply_eq] using diagonalPullback_entry K I w i i

theorem monomial_mem_range (x : Character I) :
    (AddMonoidAlgebra.single x 1 : SpecialCoordinateRing I K) ∈
      (diagonalPullback K I w).range := by
  obtain ⟨b, hb⟩ := exists_nonnegative_representative I x
  have hp : (∏ i, (AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1 :
      SpecialCoordinateRing I K) ^ b i) ∈ (diagonalPullback K I w).range :=
    (diagonalPullback K I w).range.prod_mem (fun i _ =>
      (diagonalPullback K I w).range.pow_mem (coordinate_monomial_mem_range I K w i) (b i))
  have he : (∏ i, (AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1 :
      SpecialCoordinateRing I K) ^ b i) = AddMonoidAlgebra.single x 1 := by
    simp only [AddMonoidAlgebra.single_pow, one_pow]
    rw [AddMonoidAlgebra.prod_single]
    have hs : (∑ i, b i • classOf I (Pi.single i 1)) = x := by
      simpa only [natCast_zsmul] using (class_expansion I (fun i => (b i : ℤ))).trans hb
    rw [hs]
    simp only [Finset.prod_const_one]
  exact he ▸ hp

theorem diagonalPullback_surjective : Function.Surjective (diagonalPullback K I w) := by
  intro f
  apply (AlgHom.mem_range _).mp
  refine AddMonoidAlgebra.induction_on f (fun x => ?_)
    (fun x y hx hy => (diagonalPullback K I w).range.add_mem hx hy)
    (fun c x hx => (diagonalPullback K I w).range.smul_mem hx c)
  change (AddMonoidAlgebra.single x 1 : SpecialCoordinateRing I K) ∈
    (diagonalPullback K I w).range
  exact monomial_mem_range I K w x

theorem diagonalScheme_isClosedImmersion :
    IsClosedImmersion (diagonalScheme K I w).hom.hom.left := by
  rw [diagonalScheme_underlying]
  exact IsClosedImmersion.spec_of_surjective _ (diagonalPullback_surjective I K w)

end Feit.TypeADiagonalSLClosedImmersionR12
