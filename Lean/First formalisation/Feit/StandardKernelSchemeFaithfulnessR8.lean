import Feit.StandardKernelSchemeActionR8
import Feit.SpecialLinearInnerGraphSchemePointsR8
import Feit.StandardKernelAlgebraicFaithfulnessR8

/-! The genuine SL scheme action of the actual finite regular field kernel
has exactly the whole regular scalar kernel. Scalar triviality is proved
over all base algebras. In the converse direction, testing the original
finite special-group points detects the kernel; no density assertion is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardKernelSchemeFaithfulnessR8
open SpecialLinearInnerGraphSchemeR8 SpecialLinearInnerGraphSchemePointsR8
open SpecialLinearAmbientSchemeR6 FiniteFieldFixedMatricesR3

theorem fixed_special (K I : Type) [CommRing K] [Fintype I] [DecidableEq I]
    (h : GeneralLinearGroup I K) (a : Multiplicative (ZMod 2))
    (he : SpecialLinearInnerGraphSchemeR8.action K I
      (⟨h,a⟩ : SemidirectProduct _ _ (matrixGraphHom K I))=1)
    (g : SpecialLinearGroup I K) :
    h*matrixGraphHom K I a (SpecialLinearGroup.toGL g)*h⁻¹=SpecialLinearGroup.toGL g := by
  let A := CommAlgCat.of K K
  let x := (ambientPointEquiv K I A).symm g
  have hh := action_point_toGL K I h a A x
  rw [he] at hh
  change SpecialLinearGroup.toGL (ambientPointEquiv K I A
    (x ≫ 𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)).X))=_ at hh
  simp only [Category.comp_id] at hh
  have hx : ambientPointEquiv K I A x=g :=
    (ambientPointEquiv K I A).apply_symm_apply g
  have hbase : GeneralLinearInnerSchemeR7.baseMatrix K I h A=h := by
    apply Units.ext
    ext i j
    rfl
  rw [hx,hbase] at hh
  by_cases ha : a=1 <;> simpa [matrixGraphHom,ha] using hh.symm

namespace Linear
open StandardLinearKernelAlgebraicActionR8
variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

include hKL in
theorem action_kernel (hn : 3≤n) :
    (StandardKernelSchemeActionR8.Linear.action F L n p).ker=
      (StandardLinearRegularExtensionR8.scalars F n p).comap (kernel F n p).subtype := by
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
    have hh := fixed_special L (Fin n)
      (unitEmbedding (algebraMap F L) x.val.left) x.val.right.1 hx
      (SpecialLinearGroup.map (algebraMap F L) g)
    rw [SpecialLinearConjugateCoordinatesR7.toGL_map] at hh
    have hs := StandardKernelAlgebraicFaithfulnessR8.Linear.special_square F L n p x g
    rw [action_apply] at hs
    exact hs.symm.trans hh
  · intro hx
    change x.val∈StandardLinearRegularExtensionR8.scalars F n p at hx
    rcases hx with ⟨z,hz⟩
    have he : x=⟨StandardLinearRegularExtensionR8.regular F n p
        (GeneralLinearGroup.scalar (Fin n) z),rfl⟩ := Subtype.ext hz.symm
    rw [he]
    change innerHom L (Fin n) (unitEmbedding (algebraMap F L)
      (GeneralLinearGroup.scalar (Fin n) z))*graphHom L (Fin n) 1=1
    rw [map_one,mul_one,show unitEmbedding (algebraMap F L)
      (GeneralLinearGroup.scalar (Fin n) z)=GeneralLinearGroup.scalar (Fin n)
        (Units.map (algebraMap F L).toMonoidHom z) from
          GeneralLinearGroup.map_scalar (algebraMap F L) z]
    exact inner_scalar L (Fin n) _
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

include hKL in
theorem action_kernel (hn : 3≤n) :
    (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom).ker=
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
    let gSL : SpecialLinearGroup (Fin n) K :=
      ⟨g.val.val,((mem_standardSU F K hquad n g.val).mp g.property).2⟩
    have hg : SpecialLinearGroup.toGL gSL=g.val := by apply Units.ext; rfl
    have hh := fixed_special L (Fin n) (unitEmbedding e.toRingHom x.val.left.val)
      (StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq x) hx
      (SpecialLinearGroup.map e.toRingHom gSL)
    rw [SpecialLinearConjugateCoordinatesR7.toGL_map,hg,
      StandardKernelSchemeActionR8.Unitary.preferred_eq] at hh
    have hs := StandardKernelAlgebraicFaithfulnessR8.Unitary.special_square F K L hquad n p f hq e x g
    rw [action_apply] at hs
    change _=unitEmbedding e.toRingHom g.val at hh
    rw [preferredAction_apply] at hh
    split_ifs at hs hh ⊢ <;> exact hs.symm.trans hh
  · intro hx
    change x.val∈StandardUnitaryRegularExtensionR8.scalars F K hquad n p at hx
    rcases hx with ⟨z,hz⟩
    have he : x=⟨StandardUnitaryRegularExtensionR8.regular F K hquad n p
        (RegularScalarKernelR8.Unitary.scalar F K hquad n z),by
          change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
          exact map_one _⟩ := Subtype.ext hz.symm
    rw [he]
    change StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom _=1
    rw [StandardKernelSchemeActionR8.Unitary.action_element,
      StandardKernelSchemeActionR8.Unitary.sign_apply]
    have hr : (StandardUnitaryRegularExtensionR8.regular F K hquad n p
      (RegularScalarKernelR8.Unitary.scalar F K hquad n z)).right=1 := rfl
    rw [hr,if_pos rfl,map_one,mul_one]
    change innerHom L (Fin n) (unitEmbedding e.toRingHom
      (GeneralLinearGroup.scalar (Fin n) z.val))=1
    rw [show unitEmbedding e.toRingHom
      (GeneralLinearGroup.scalar (Fin n) z.val)=GeneralLinearGroup.scalar (Fin n)
        (Units.map e.toMonoidHom z.val) from GeneralLinearGroup.map_scalar e.toRingHom z.val]
    exact inner_scalar L (Fin n) _
end Unitary
end Feit.StandardKernelSchemeFaithfulnessR8
