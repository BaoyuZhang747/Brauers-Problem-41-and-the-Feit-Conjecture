import Feit.RegularSemilinearExtensionR8
import Feit.StandardLinearRegularActionR8
import Feit.RegularScalarKernelR8

/-! The genuine finite regular linear semilinear extension contains the
original GL faithfully. Its action on original SL has exactly the entire
embedded scalar kernel and, under the old classification guards, full image. -/
noncomputable section
namespace Feit.StandardLinearRegularExtensionR8
open Matrix
variable (F : Type) [Field F] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev Extension := RegularSemilinearExtensionR8.Extension (StandardLinearRegularActionR8.productAction F (Fin n) p)

def regular : GeneralLinearGroup (Fin n) F→*Extension F n p := SemidirectProduct.inl

def special : SpecialLinearGroup (Fin n) F→*Extension F n p := (regular F n p).comp SpecialLinearGroup.toGL

def action : Extension F n p→*MulAut (SpecialLinearGroup (Fin n) F) :=
  RegularSemilinearExtensionR8.action SpecialLinearGroup.toGL (RegularGroupConjugationR7.Linear.action F n)
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
    (StandardLinearRegularActionR8.square F (Fin n) p)

def scalars : Subgroup (Extension F n p) :=
  ((regular F n p).comp (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F)).range

def stabilizer (chi : Irr (SpecialLinearGroup (Fin n) F)) : Subgroup (Extension F n p) :=
  (SelectorStabilizerGeometryR2.automorphisms chi).comap (action F n p)

theorem regular_injective : Function.Injective (regular F n p) := SemidirectProduct.inl_injective

theorem special_injective : Function.Injective (special F n p) :=
  (regular_injective F n p).comp (RegularGroupConjugationR7.Linear.inclusion_injective F n)

theorem action_element (g : GeneralLinearGroup (Fin n) F)
    (q : Multiplicative (ZMod 2)×(F≃ₐ[ZMod p]F)) :
    action F n p (⟨g,q⟩ : Extension F n p)=
      RegularGroupConjugationR7.Linear.action F n g*StandardLinearGraphFieldOuterR7.productAction F (Fin n) p q := rfl

theorem special_conjugation (x : Extension F n p) (g : SpecialLinearGroup (Fin n) F) :
    special F n p (action F n p x g)=x*special F n p g*x⁻¹ :=
  RegularSemilinearExtensionR8.special_conjugation _ _ _ _ _ _ _ x g

variable [Finite F] (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

instance finite : Finite (Extension F n p) := inferInstance

include hKL in
theorem action_kernel (hn : 3≤n) : (action F n p).ker=scalars F n p := by
  have hk := RegularSemilinearExtensionR8.action_kernel SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.action F n) (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n) (StandardLinearRegularActionR8.square F (Fin n) p)
    (StandardLinearStabilizerImageR7.projection F (Fin n))
    (StandardLinearStabilizerImageR7.conjugation_projection F (Fin n))
    (StandardLinearGraphFieldOuterR7.outerHom_injective F (Fin n) p hKL (by simpa using hn))
  rw [RegularScalarKernelR8.Linear.kernel_eq F n (by omega)] at hk
  simpa only [scalars,MonoidHom.range_comp,regular,action,
    RegularSemilinearExtensionR8.regular] using hk

include hKL in
theorem action_surjective (hn : 3≤n) : Function.Surjective (action F n p) := by
  apply RegularSemilinearExtensionR8.action_surjective SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.action F n) (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n) (StandardLinearRegularActionR8.square F (Fin n) p)
    (StandardLinearStabilizerImageR7.projection F (Fin n))
  · exact StandardLinearStabilizerImageR7.projection_kernel F (Fin n) p hKL (by simpa using hn)
  · exact StandardLinearGraphFieldOuterR7.outerHom_surjective F (Fin n) p hKL (by simpa using hn)

include hKL in
theorem stabilizer_image (hn : 3≤n) (chi : Irr (SpecialLinearGroup (Fin n) F)) :
    (stabilizer F n p chi).map (action F n p)=SelectorStabilizerGeometryR2.automorphisms chi :=
  Subgroup.map_comap_eq_self_of_surjective (action_surjective F n p hKL hn) _

include hKL in
theorem scalars_le_stabilizer (hn : 3≤n) (chi : Irr (SpecialLinearGroup (Fin n) F)) :
    scalars F n p≤stabilizer F n p chi := by
  rw [←action_kernel F n p hKL hn]
  intro x hx
  change action F n p x∈SelectorStabilizerGeometryR2.automorphisms chi
  rw [show action F n p x=1 from hx]
  exact Subgroup.one_mem _

end Feit.StandardLinearRegularExtensionR8
