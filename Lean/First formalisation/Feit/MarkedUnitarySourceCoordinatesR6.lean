import Feit.MarkedUnitaryDomainReturnsR6
import Feit.MarkedUnitarySpecialNormalizerR6
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.OrdinarySelectorCoordinateTransportR6
import Feit.SelectorRealizationCoordinatesR3
import Feit.OrdinaryConstituentCountTransportR6

/-! The actual marked standard SU and its proper parabolic are transported
to the original source rank. The same inclusion, constituent, beta and
matched-cover coefficient representations are retained. Perfectness and
the simple whole-center quotient use the registered universal input only
at the original numerical rank, with the SU_3(2) exception excluded. -/

noncomputable section
namespace Feit.MarkedUnitarySourceCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitarySpecialNormalizerR6 SelectorStabilizerGeometryR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v n : ℕ) (hsize : 2*l+v=n)

local instance finiteGU (r : ℕ) : Finite (standardGU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteSU (r : ℕ) : Finite (standardSU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def specialEquiv : standardSU F K hquad (2*l+v) ≃* standardSU F K hquad n := by
  subst n
  exact MulEquiv.refl _

theorem inclusion_square (x : standardSU F K hquad (2*l+v)) :
    MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad hsize (toGU F K hquad (2*l+v) x) =
      toGU F K hquad n (specialEquiv F K hquad l v n hsize x) := by
  subst n
  rfl

def centralQuotientEquiv :
    StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v) ≃*
      StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n := by
  let e:=specialEquiv F K hquad l v n hsize
  apply QuotientGroup.congr _ _ e
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact MulEquivClass.apply_mem_center e hy
  · intro hx
    exact ⟨e.symm x,MulEquivClass.apply_mem_center e.symm hx,e.apply_symm_apply x⟩

include hsize in
theorem classical_structure
    (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
    (hn : 3≤n) (hq : n=3 → 2<Nat.card F) :
    Group.IsPerfect (standardSU F K hquad (2*l+v)) ∧
      IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v)) := by
  have h:=hClassical F K hquad n hn hq
  let : Group.IsPerfect (standardSU F K hquad n):=h.1
  let : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n):=h.2
  exact ⟨Group.IsPerfect.ofSurjective
    (f := (specialEquiv F K hquad l v n hsize).symm.toMonoidHom)
    (specialEquiv F K hquad l v n hsize).symm.surjective,
    (centralQuotientEquiv F K hquad l v n hsize).isSimpleGroup⟩

def sourceParabolic : Subgroup (standardSU F K hquad n) :=
  OrdinarySelectorCoordinateTransportR6.upper (specialEquiv F K hquad l v n hsize)
    (standardSpecialParabolic F K hquad l v)

def parabolicEquiv : standardSpecialParabolic F K hquad l v ≃* sourceParabolic F K hquad l v n hsize :=
  OrdinarySelectorCoordinateTransportR6.upperEquiv (specialEquiv F K hquad l v n hsize)
    (standardSpecialParabolic F K hquad l v)

def sourceCharacter (beta : Irr (standardSpecialParabolic F K hquad l v)) :
    Irr (sourceParabolic F K hquad l v n hsize) :=
  OrdinarySelectorCoordinateTransportR6.eta (specialEquiv F K hquad l v n hsize)
    (standardSpecialParabolic F K hquad l v) beta

theorem sourceCharacter_original (beta : Irr (standardSpecialParabolic F K hquad l v))
    (u : standardSpecialParabolic F K hquad l v) :
    sourceCharacter F K hquad l v n hsize beta (parabolicEquiv F K hquad l v n hsize u)=beta u :=
  OrdinarySelectorCoordinateTransportR6.eta_original _ _ _ _

theorem sourceCharacter_field (beta : Irr (standardSpecialParabolic F K hquad l v)) :
    (sourceCharacter F K hquad l v n hsize beta).field=beta.field :=
  OrdinarySelectorCoordinateTransportR6.eta_field _ _ _

theorem sourceParabolic_proper (hl : 0<l) : sourceParabolic F K hquad l v n hsize<⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply standardSpecialParabolic_ne_top F K hquad l v hl
  apply Subgroup.map_injective (f := (specialEquiv F K hquad l v n hsize).toMonoidHom)
    (specialEquiv F K hquad l v n hsize).injective
  change sourceParabolic F K hquad l v n hsize = Subgroup.map _ ⊤
  rw [he,Subgroup.map_top_of_surjective _ (specialEquiv F K hquad l v n hsize).surjective]

theorem center_le_sourceParabolic (hl : 0<l) :
    Subgroup.center (standardSU F K hquad n)≤sourceParabolic F K hquad l v n hsize := by
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  intro x hx
  refine ⟨(specialEquiv F K hquad l v n hsize).symm x,?_,
    (specialEquiv F K hquad l v n hsize).apply_symm_apply x⟩
  exact whole_standard_special_center_le F K hquad l v (ringChar F) hl
    (MulEquivClass.apply_mem_center (specialEquiv F K hquad l v n hsize).symm hx)

theorem constituent_pullback (rho : Irr (standardGU F K hquad n))
    (chi : Irr (standardSU F K hquad n)) :
    Irr.LiesAbove (toGU F K hquad (2*l+v))
      (VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad l v n hsize) chi)
      (VirtualFiberProduct.pullbackIrr (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad hsize) rho) ↔
        Irr.LiesAbove (toGU F K hquad n) chi rho :=
  OrdinaryConstituentCountTransportR6.liesAbove_of_square
    (specialEquiv F K hquad l v n hsize) (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad hsize)
    (toGU F K hquad (2*l+v)) (toGU F K hquad n)
    (inclusion_square F K hquad l v n hsize) chi rho

theorem source_matched (chi : Irr (standardSU F K hquad n))
    (beta : Irr (standardSpecialParabolic F K hquad l v))
    (Q : CyclotomicMatchedPairRealization (standardSU F K hquad (2*l+v))
      (VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad l v n hsize) chi).realization
      (automorphisms (VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad l v n hsize) chi)))
    (E : standardSpecialParabolic F K hquad l v ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient))
    (hE : ∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val)
    (htrace : ∀ u, Q.pair.alpha.character (E u)=beta u) :
    ∃ Q0 : CyclotomicMatchedPairRealization (standardSU F K hquad n)
      chi.realization (automorphisms chi),
      ∃ E0 : sourceParabolic F K hquad l v n hsize ≃* (Q0.normal ⊓ Q0.lower : Subgroup Q0.ambient),
        (∀ u, Q0.normalEquiv ⟨(E0 u).val,(E0 u).property.1⟩=u.val) ∧
        (∀ u, Q0.pair.alpha.character (E0 u)=sourceCharacter F K hquad l v n hsize beta u) := by
  let Q0 := SelectorRealizationCoordinatesR3.transport (specialEquiv F K hquad l v n hsize)
    (VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad l v n hsize) chi) chi
    (fun x => VirtualFiberProduct.pullbackIrr_apply _ _ x) Q
  refine ⟨Q0,(parabolicEquiv F K hquad l v n hsize).symm.trans E,?_,?_⟩
  · intro u
    change specialEquiv F K hquad l v n hsize
      (Q.normalEquiv ⟨(E ((parabolicEquiv F K hquad l v n hsize).symm u)).val,
        (E ((parabolicEquiv F K hquad l v n hsize).symm u)).property.1⟩)=u.val
    rw [hE]
    exact congrArg Subtype.val ((parabolicEquiv F K hquad l v n hsize).apply_symm_apply u)
  · intro u
    change Q.pair.alpha.character (E ((parabolicEquiv F K hquad l v n hsize).symm u))=
      sourceCharacter F K hquad l v n hsize beta u
    rw [htrace]
    have he := sourceCharacter_original F K hquad l v n hsize beta ((parabolicEquiv F K hquad l v n hsize).symm u)
    rw [(parabolicEquiv F K hquad l v n hsize).apply_symm_apply] at he
    exact he.symm

end Feit.MarkedUnitarySourceCoordinatesR6
