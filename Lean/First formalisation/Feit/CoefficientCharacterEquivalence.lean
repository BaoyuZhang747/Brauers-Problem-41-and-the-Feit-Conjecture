import Feit.ScalarExtensionEvaluation
import Feit.CharacterHom

/-!
# Character equality descends to an actual coefficient-field equivalence

The matrices are given over a field embedded in the complex numbers. Equality
of their complex characters and irreducibility of the first complex extension
construct an invertible intertwiner over the original coefficient field.
No realization over a character field or descent hypothesis is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit

variable {K G m n : Type*} [Field K] [Group G] [Finite G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem coefficientEquiv_of_complex_character_eq
    (φ : K →+* ℂ) (R : Representation K G (m → K))
    (S : Representation K G (n → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ R)]
    (hchar : (coordinateScalarExtension φ R).character =
      (coordinateScalarExtension φ S).character) :
    Nonempty (Representation.Equiv R S) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Algebra K ℂ := φ.toAlgebra
  have hφ : algebraMap K ℂ = φ := rfl
  have hdimHom : Module.finrank K (Representation.IntertwiningMap R S) = 1 := by
    rw [← finrank_intertwiningMap_map φ R S]
    exact finrank_intertwining_eq_one_of_character_eq _ _ hchar
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)
    (M := Representation.IntertwiningMap R S)).mp (by omega :
      0 < Module.finrank K (Representation.IntertwiningMap R S))
  let fC := explicitHomScalarExtensionEquiv (L := ℂ) R S
    (TensorProduct.tmul K (1 : ℂ) f)
  have hmat : LinearMap.toMatrix' fC.toLinearMap =
      (LinearMap.toMatrix' f.toLinearMap).map φ := by
    simpa only [one_smul, hφ] using
      explicitHomScalarExtensionEquiv_tmul_matrix (L := ℂ) R S (1 : ℂ) f
  have hfC : fC ≠ 0 := by
    intro hz
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.toMatrix'.injective
    ext i j
    apply φ.injective
    have hh := congrFun (congrFun hmat i) j
    simpa [hz] using hh.symm
  have hinjC : Function.Injective fC :=
    (Representation.IsIrreducible.injective_or_eq_zero fC).resolve_right hfC
  have hinj : Function.Injective f := by
    intro x y hxy
    have heq : (fun i => φ (x i)) = (fun i => φ (y i)) := by
      apply hinjC
      have hx := explicitHomScalarExtensionEquiv_tmul_apply (L := ℂ) R S (1 : ℂ) f x
      have hy := explicitHomScalarExtensionEquiv_tmul_apply (L := ℂ) R S (1 : ℂ) f y
      simp only [hφ, one_mul] at hx hy
      exact hx.trans ((congrArg (fun z : n → K => fun i => φ (z i)) hxy).trans hy.symm)
    funext i
    exact φ.injective (congrFun heq i)
  have hdim : Module.finrank K (m → K) = Module.finrank K (n → K) := by
    have hh := congrFun hchar 1
    simp only [Representation.char_one, Module.finrank_pi] at hh ⊢
    exact_mod_cast hh
  exact ⟨f.ofBijective ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩⟩

end Feit
