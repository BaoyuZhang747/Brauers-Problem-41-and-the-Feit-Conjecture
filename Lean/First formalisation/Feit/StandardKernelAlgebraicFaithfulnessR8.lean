import Feit.StandardKernelAlgebraicPropertiesR8

/-! The actual algebraic matrix action of the finite field kernel has
exactly the entire regular scalar kernel. Faithfulness is checked on the
original finite special group through its literal embedding square. -/
noncomputable section
open scoped Classical
namespace Feit.StandardKernelAlgebraicFaithfulnessR8
open Matrix FiniteFieldFixedMatricesR3

namespace Linear
open StandardLinearKernelAlgebraicActionR8
variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

theorem special_square (x : kernel F n p) (g : SpecialLinearGroup (Fin n) F) :
    action F L n p x (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g))=
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL
        (StandardLinearRegularExtensionR8.action F n p x.val g)) := by
  rw [inclusion_square]
  congr 1
  exact (RegularSemilinearExtensionR8.action_square _ _ _ _ _ _ _ x.val g).symm

include hKL in
theorem action_kernel (hn : 3≤n) :
    (action F L n p).ker=(StandardLinearRegularExtensionR8.scalars F n p).comap (kernel F n p).subtype := by
  ext x
  constructor
  · intro hx
    change x.val∈StandardLinearRegularExtensionR8.scalars F n p
    rw [←StandardLinearRegularExtensionR8.action_kernel F n p hKL hn]
    change StandardLinearRegularExtensionR8.action F n p x.val=1
    apply MulEquiv.ext
    intro g
    apply RegularGroupConjugationR7.Linear.inclusion_injective F n
    apply unitEmbedding_injective (algebraMap F L)
    have hh := special_square F L n p x g
    change action F L n p x=1 at hx
    rw [hx] at hh
    exact hh.symm
  · intro hx
    change x.val∈StandardLinearRegularExtensionR8.scalars F n p at hx
    rcases hx with ⟨z,hz⟩
    have he : x=⟨StandardLinearRegularExtensionR8.regular F n p
        (GeneralLinearGroup.scalar (Fin n) z),rfl⟩ := Subtype.ext hz.symm
    rw [he]
    exact StandardKernelAlgebraicPropertiesR8.Linear.scalar_trivial F L n p z
end Linear

namespace Unitary
open StandardUnitaryKernelAlgebraicActionR8 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F=p^f) (e : K→ₐ[F]L)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

theorem special_square (x : kernel F K hquad n p f) (g : standardSU F K hquad n) :
    action F K L hquad n p f hq e.toRingHom x (unitEmbedding e.toRingHom g.val)=
      unitEmbedding e.toRingHom (StandardUnitaryRegularExtensionR8.action F K hquad n p x.val g).val := by
  have hh := inclusion_square F K L hquad n p f hq e.toRingHom x (toGU F K hquad n g)
  have hs := RegularSemilinearExtensionR8.action_square
    (toGU F K hquad n) (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (StandardUnitaryRegularActionR8.square F K hquad n p) x.val g
  exact hh.trans (congrArg (fun a : standardGU F K hquad n => unitEmbedding e.toRingHom a.val) hs.symm)

include hKL in
theorem action_kernel (hn : 3≤n) :
    (action F K L hquad n p f hq e.toRingHom).ker=
      (StandardUnitaryRegularExtensionR8.scalars F K hquad n p).comap (kernel F K hquad n p f).subtype := by
  ext x
  constructor
  · intro hx
    change x.val∈StandardUnitaryRegularExtensionR8.scalars F K hquad n p
    rw [←StandardUnitaryRegularExtensionR8.action_kernel F K hquad n p hKL hn]
    change StandardUnitaryRegularExtensionR8.action F K hquad n p x.val=1
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    apply unitEmbedding_injective e.toRingHom
    have hh := special_square F K L hquad n p f hq e x g
    change action F K L hquad n p f hq e.toRingHom x=1 at hx
    rw [hx] at hh
    exact hh.symm
  · intro hx
    change x.val∈StandardUnitaryRegularExtensionR8.scalars F K hquad n p at hx
    rcases hx with ⟨z,hz⟩
    have he : x=⟨StandardUnitaryRegularExtensionR8.regular F K hquad n p
        (RegularScalarKernelR8.Unitary.scalar F K hquad n z),by
          change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
          exact map_one _⟩ := Subtype.ext hz.symm
    rw [he]
    exact StandardKernelAlgebraicPropertiesR8.Unitary.scalar_trivial F K L hquad n p f hq e z
end Unitary
end Feit.StandardKernelAlgebraicFaithfulnessR8
