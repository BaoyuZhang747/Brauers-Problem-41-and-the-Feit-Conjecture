import Feit.IntegralFunctionBasis
import Feit.PrimeRegular
import Mathlib.LinearAlgebra.Span.Basic

/-! Explicit changes of group-element and ordinary-character coordinates
preserve the source integral lattice basis. No basis assertion is added by
the coordinate change. -/

noncomputable section
namespace Feit.IntegralFunctionBasis

variable {I I' J T U M : Type*} [AddCommGroup M]

def functionPullback (d : T ≃ U) : (U → M) →ₗ[ℤ] (T → M) where
  toFun f := f ∘ d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem functionPullback_injective (d : T ≃ U) : Function.Injective (functionPullback (M := M) d) := by
  intro f g h
  funext u
  simpa [functionPullback] using congrFun h (d.symm u)

theorem of_coordinates (e : I ≃ I') (d : T ≃ U)
    (a : I' → U → M) (b : J → U → M)
    (h : IsBasisOfLattice (fun i t => a (e i) (d t)) (fun j t => b j (d t))) :
    IsBasisOfLattice a b := by
  have hi : LinearIndependent ℤ (a ∘ e) :=
    LinearIndependent.of_comp (functionPullback d) h.1
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, e.apply_symm_apply] using hi.comp e.symm e.symm.injective
  · apply Submodule.map_injective_of_injective (functionPullback_injective d)
    have hh := h.2
    change Submodule.span ℤ (Set.range ((functionPullback (M := M) d) ∘ (a ∘ e))) =
      Submodule.span ℤ (Set.range ((functionPullback (M := M) d) ∘ b)) at hh
    simpa only [Set.range_comp, Set.range_eq_univ.mpr e.surjective,
      Set.image_univ, Submodule.span_image] using hh

end Feit.IntegralFunctionBasis

namespace Feit

def primeRegularGroupEquiv {G H : Type*} [Group G] [Group H]
    (p : ℕ) (e : G ≃* H) : PrimeRegularElement (G := G) p ≃ PrimeRegularElement (G := H) p where
  toFun g := ⟨e g.val, g.property.map e.toMonoidHom⟩
  invFun h := ⟨e.symm h.val, h.property.map e.symm.toMonoidHom⟩
  left_inv g := Subtype.ext (e.symm_apply_apply g.val)
  right_inv h := Subtype.ext (e.apply_symm_apply h.val)

end Feit
