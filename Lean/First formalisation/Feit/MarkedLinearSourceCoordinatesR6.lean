import Feit.MarkedLinearStandardProjectionR6
import Feit.MarkedLinearParabolicNormalizerR6
import Feit.MarkedLinearParabolicProperR6
import Feit.StandardLinearCharacterCoordinatesR3
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.OrdinarySelectorCoordinateTransportR6
import Feit.SelectorRealizationCoordinatesR3
import Feit.OrdinaryConstituentCountTransportR6

/-! The actual marked block SL and its proper parabolic are transported to
the original standard rank. The same inclusion, character and matched cover
are retained. Perfectness and simple whole-center quotient follow from the
registered universal classical input at the original numerical rank. -/

noncomputable section
namespace Feit.MarkedLinearSourceCoordinatesR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearStandardProjectionR6 SelectorStabilizerGeometryR2

variable (K : Type) [Field K] [Finite K] (l v n : ℕ) (hsize : 2*l+v=n)

def specialEquiv : Matrix.SpecialLinearGroup (Index l v) K ≃*
    Matrix.SpecialLinearGroup (Fin n) K :=
  StandardLinearCharacterCoordinatesR3.specialReindex K (indexEquiv l v n hsize)

omit [Finite K] in
theorem inclusion_square (x : Matrix.SpecialLinearGroup (Index l v) K) :
    ambientEquiv K l v n hsize (Matrix.SpecialLinearGroup.toGL x)=
      Matrix.SpecialLinearGroup.toGL (specialEquiv K l v n hsize x) :=
  (StandardLinearCharacterCoordinatesR3.toGL_specialReindex K
    (indexEquiv l v n hsize) x).symm

def centralQuotientEquiv :
    StandardLinearQuotientGenerationInputR3.centralQuotient K (Index l v) ≃*
      StandardLinearQuotientGenerationInputR3.centralQuotient K (Fin n) := by
  let e:=specialEquiv K l v n hsize
  apply QuotientGroup.congr _ _ e
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact MulEquivClass.apply_mem_center e hy
  · intro hx
    exact ⟨e.symm x,MulEquivClass.apply_mem_center e.symm hx,e.apply_symm_apply x⟩

include hsize in
theorem classical_structure
    (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
    (hn : 3≤n) :
    Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) K) ∧
      IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K (Index l v)) := by
  have h:=hClassical K n hn
  let : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin n) K):=h.1
  let : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K (Fin n)):=h.2
  exact ⟨Group.IsPerfect.ofSurjective
    (f := (specialEquiv K l v n hsize).symm.toMonoidHom)
    (specialEquiv K l v n hsize).symm.surjective,
    (centralQuotientEquiv K l v n hsize).isSimpleGroup⟩

def sourceParabolic : Subgroup (Matrix.SpecialLinearGroup (Fin n) K) :=
  OrdinarySelectorCoordinateTransportR6.upper (specialEquiv K l v n hsize)
    (specialParabolic K l v)

def parabolicEquiv : specialParabolic K l v ≃* sourceParabolic K l v n hsize :=
  OrdinarySelectorCoordinateTransportR6.upperEquiv (specialEquiv K l v n hsize)
    (specialParabolic K l v)

def sourceCharacter (beta : Irr (specialParabolic K l v)) : Irr (sourceParabolic K l v n hsize) :=
  OrdinarySelectorCoordinateTransportR6.eta (specialEquiv K l v n hsize)
    (specialParabolic K l v) beta

omit [Finite K] in
theorem sourceCharacter_original (beta : Irr (specialParabolic K l v))
    (u : specialParabolic K l v) :
    sourceCharacter K l v n hsize beta (parabolicEquiv K l v n hsize u)=beta u :=
  OrdinarySelectorCoordinateTransportR6.eta_original _ _ _ _

omit [Finite K] in
theorem sourceCharacter_field (beta : Irr (specialParabolic K l v)) :
    (sourceCharacter K l v n hsize beta).field=beta.field :=
  OrdinarySelectorCoordinateTransportR6.eta_field _ _ _

omit [Finite K] in
theorem sourceParabolic_proper (hl : 0<l) : sourceParabolic K l v n hsize<⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply MarkedLinearParabolicProperR6.specialParabolic_ne_top K l v hl
  apply Subgroup.map_injective (f := (specialEquiv K l v n hsize).toMonoidHom)
    (specialEquiv K l v n hsize).injective
  change sourceParabolic K l v n hsize = Subgroup.map _ ⊤
  rw [he,Subgroup.map_top_of_surjective _ (specialEquiv K l v n hsize).surjective]

omit [Finite K] in
theorem center_le_sourceParabolic :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)≤sourceParabolic K l v n hsize := by
  intro x hx
  refine ⟨(specialEquiv K l v n hsize).symm x,?_,(specialEquiv K l v n hsize).apply_symm_apply x⟩
  exact MarkedLinearParabolicProperR6.center_le_specialParabolic K l v
    (MulEquivClass.apply_mem_center (specialEquiv K l v n hsize).symm hx)

theorem constituent_pullback (rho : Irr (Matrix (Fin n) (Fin n) K)ˣ)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) K)) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
      (VirtualFiberProduct.pullbackIrr (specialEquiv K l v n hsize) chi)
      (VirtualFiberProduct.pullbackIrr (ambientEquiv K l v n hsize) rho) ↔
        Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho :=
  OrdinaryConstituentCountTransportR6.liesAbove_of_square
    (specialEquiv K l v n hsize) (ambientEquiv K l v n hsize)
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL
    (inclusion_square K l v n hsize) chi rho

theorem source_matched (chi : Irr (Matrix.SpecialLinearGroup (Fin n) K))
    (beta : Irr (specialParabolic K l v))
    (Q : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Index l v) K)
      (VirtualFiberProduct.pullbackIrr (specialEquiv K l v n hsize) chi).realization
      (automorphisms (VirtualFiberProduct.pullbackIrr (specialEquiv K l v n hsize) chi)))
    (E : specialParabolic K l v ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient))
    (hE : ∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val)
    (htrace : ∀ u, Q.pair.alpha.character (E u)=beta u) :
    ∃ Q0 : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) K)
      chi.realization (automorphisms chi),
      ∃ E0 : sourceParabolic K l v n hsize ≃* (Q0.normal ⊓ Q0.lower : Subgroup Q0.ambient),
        (∀ u, Q0.normalEquiv ⟨(E0 u).val,(E0 u).property.1⟩=u.val) ∧
        (∀ u, Q0.pair.alpha.character (E0 u)=sourceCharacter K l v n hsize beta u) := by
  let Q0 := SelectorRealizationCoordinatesR3.transport (specialEquiv K l v n hsize)
    (VirtualFiberProduct.pullbackIrr (specialEquiv K l v n hsize) chi) chi
    (fun x => VirtualFiberProduct.pullbackIrr_apply _ _ x) Q
  refine ⟨Q0,(parabolicEquiv K l v n hsize).symm.trans E,?_,?_⟩
  · intro u
    change specialEquiv K l v n hsize
      (Q.normalEquiv ⟨(E ((parabolicEquiv K l v n hsize).symm u)).val,
        (E ((parabolicEquiv K l v n hsize).symm u)).property.1⟩)=u.val
    rw [hE]
    exact congrArg Subtype.val ((parabolicEquiv K l v n hsize).apply_symm_apply u)
  · intro u
    change Q.pair.alpha.character (E ((parabolicEquiv K l v n hsize).symm u))=
      sourceCharacter K l v n hsize beta u
    rw [htrace]
    have he := sourceCharacter_original K l v n hsize beta ((parabolicEquiv K l v n hsize).symm u)
    rw [(parabolicEquiv K l v n hsize).apply_symm_apply] at he
    exact he.symm

end Feit.MarkedLinearSourceCoordinatesR6
