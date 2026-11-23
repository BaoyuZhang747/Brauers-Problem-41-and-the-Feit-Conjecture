import Feit.GeneralLinearDeterminantQuotientR3
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Literal linear automorphisms sending any nonzero vector to any other.
Used in the actual p-core calculation for the marked parabolic Levi. -/

noncomputable section
namespace Feit.GeneralLinearNonzeroTransitivityR6

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem exists_equiv_apply {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e x=y := by
  let ex := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let ey := LinearEquiv.toSpanNonzeroSingleton K V y hy
  let f := ex.symm.trans ey
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,?_⟩
  have hf : f (ex 1)=ey 1 := by
    change ey (ex.symm (ex 1))=ey 1
    rw [LinearEquiv.symm_apply_apply]
  have h := (hg (ex 1)).symm.trans (congrArg Subtype.val hf)
  simpa only [ex,ey,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using h

theorem exists_unit_smul {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : LinearMap.GeneralLinearGroup K V, g • x=y := by
  obtain ⟨e,he⟩ := exists_equiv_apply K V hx hy
  exact ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e,he⟩

end Feit.GeneralLinearNonzeroTransitivityR6
