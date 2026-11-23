import Feit.RegularSemilinearExtensionR8
import Feit.StandardUnitaryRegularActionR8
import Feit.RegularScalarKernelR8

/-! The genuine finite regular unitary semilinear extension contains the
original GU faithfully and keeps the entire norm-one scalar action kernel. -/
noncomputable section
namespace Feit.StandardUnitaryRegularExtensionR8
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev Extension := RegularSemilinearExtensionR8.Extension (StandardUnitaryRegularActionR8.regularAction F K hquad n p)

def regular : standardGU F K hquad n→*Extension F K hquad n p := SemidirectProduct.inl

def special : standardSU F K hquad n→*Extension F K hquad n p := (regular F K hquad n p).comp (toGU F K hquad n)

def action : Extension F K hquad n p→*MulAut (standardSU F K hquad n) :=
  RegularSemilinearExtensionR8.action (toGU F K hquad n) (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (StandardUnitaryRegularActionR8.square F K hquad n p)

def scalars : Subgroup (Extension F K hquad n p) :=
  ((regular F K hquad n p).comp (RegularScalarKernelR8.Unitary.scalar F K hquad n)).range

def stabilizer (chi : Irr (standardSU F K hquad n)) : Subgroup (Extension F K hquad n p) :=
  (SelectorStabilizerGeometryR2.automorphisms chi).comap (action F K hquad n p)

theorem regular_injective : Function.Injective (regular F K hquad n p) := SemidirectProduct.inl_injective

theorem special_injective : Function.Injective (special F K hquad n p) :=
  (regular_injective F K hquad n p).comp (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)

theorem action_element (g : standardGU F K hquad n) (q : K≃ₐ[ZMod p]K) :
    action F K hquad n p (⟨g,q⟩ : Extension F K hquad n p)=
      RegularGroupConjugationR7.Unitary.action F K hquad n g*StandardUnitaryRegularActionR8.specialAction F K hquad n p q := rfl

theorem special_conjugation (x : Extension F K hquad n p) (g : standardSU F K hquad n) :
    special F K hquad n p (action F K hquad n p x g)=x*special F K hquad n p g*x⁻¹ :=
  RegularSemilinearExtensionR8.special_conjugation _ _ _ _ _ _ _ x g

instance finite : Finite (Extension F K hquad n p) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem action_kernel (hn : 3≤n) : (action F K hquad n p).ker=scalars F K hquad n p := by
  have hfaith : Function.Injective ((SourceUnitaryActionOuterR7.projection F K hquad n).comp
      (StandardUnitaryRegularActionR8.specialAction F K hquad n p)) := by
    rw [StandardUnitaryRegularActionR8.projection_action]
    exact StandardUnitaryCyclicOuterR7.coefficientHom_injective F K hquad n p hKL hn
  have hk := RegularSemilinearExtensionR8.action_kernel (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n) (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n) (StandardUnitaryRegularActionR8.square F K hquad n p)
    (SourceUnitaryActionOuterR7.projection F K hquad n)
    (SourceUnitaryActionOuterR7.conjugation_projection F K hquad n) hfaith
  rw [RegularScalarKernelR8.Unitary.kernel_eq F K hquad n hn] at hk
  simpa only [scalars,MonoidHom.range_comp,regular,action,RegularSemilinearExtensionR8.regular] using hk

include hKL in
theorem action_surjective (hn : 3≤n) : Function.Surjective (action F K hquad n p) := by
  apply RegularSemilinearExtensionR8.action_surjective (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n) (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n) (StandardUnitaryRegularActionR8.square F K hquad n p)
    (SourceUnitaryActionOuterR7.projection F K hquad n)
  · exact StandardUnitaryStabilizerImageR7.projection_kernel F K hquad n hKL hn
  · rw [StandardUnitaryRegularActionR8.projection_action]
    exact StandardUnitaryCyclicOuterR7.coefficientHom_surjective F K hquad n p hKL hn

include hKL in
theorem stabilizer_image (hn : 3≤n) (chi : Irr (standardSU F K hquad n)) :
    (stabilizer F K hquad n p chi).map (action F K hquad n p)=SelectorStabilizerGeometryR2.automorphisms chi :=
  by
  exact Subgroup.map_comap_eq_self_of_surjective (action_surjective F K hquad n p hKL hn) _

include hKL in
theorem scalars_le_stabilizer (hn : 3≤n) (chi : Irr (standardSU F K hquad n)) :
    scalars F K hquad n p≤stabilizer F K hquad n p chi := by
  rw [←action_kernel F K hquad n p hKL hn]
  intro x hx
  change action F K hquad n p x∈SelectorStabilizerGeometryR2.automorphisms chi
  rw [show action F K hquad n p x=1 from hx]
  exact Subgroup.one_mem _

end Feit.StandardUnitaryRegularExtensionR8
