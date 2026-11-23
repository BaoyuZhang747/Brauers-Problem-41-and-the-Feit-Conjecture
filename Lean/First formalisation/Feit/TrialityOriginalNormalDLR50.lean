import Feit.TrialityOriginalNormalTranslationR50
import Feit.CompactSupportEquivariantContextR9

/-! Original T3 normal-only comparison, with three distinct operators.
The stable-radical variety is not identified with the varying-radical
variety. The precise published radical-independence clause is used only
on the same rational series and normal product. The varying variety is
compared to the original ordinary one by an actual equivariant geometric
context (constructed by TrialityOriginalProductTraceR50). The universal
ordinary cohomological definition and selected signed induction then give
the required signed normal contraction. No desired hDL or local pair is
an input, and no full-primary equivariance is inferred. -/
noncomputable section
set_option Elab.async false
open CategoryTheory
namespace Feit.TrialityOriginalNormalDLR50
open ClassicalCompactSupportInterfaceR8 HomogeneousQuotientTranslationsR8
open TrialityOriginalPrimarySchemeSourceR50 TrialityOriginalNormalTranslationR50

variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  {A : Type} [Group A] [Finite A]
  (N B : Subgroup A) [N.Normal] (G3 : SchemeData k N B)
  (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
  (D : CompactSupportEquivariantContextR9.Input k (N × N.subgroupOf B))

def lowerToB : N.subgroupOf B →* B :=
  (HomogeneousLangFiberProductActionR8.normalToB N B).comp
    (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B).toMonoidHom

def radicalOnLower (m : N.subgroupOf B) : Aut G3.U :=
  G3.radical (lowerToB N B m)

def imageOnLower (m : N.subgroupOf B) : Aut G3.V :=
  G3.image (lowerToB N B m)

theorem radical_normalizes (m : N.subgroupOf B) :
    Normalizes k (i:=G3.i) (lowerPoint N B G3 m) (radicalOnLower N B G3 m).hom :=
  HomogeneousLangFiberProductActionR8.normalizes_of_inner k G3.point G3.ambient
    G3.radical G3.radical_square
    (HomogeneousLangFiberProductActionR8.normalToN N B
      (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))
    (lowerToB N B m) (G3.inner (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))

theorem image_normalizes (m : N.subgroupOf B) :
    Normalizes k (i:=G3.j) (lowerPoint N B G3 m) (imageOnLower N B G3 m).hom :=
  HomogeneousLangFiberProductActionR8.normalizes_of_inner k G3.point G3.ambient
    G3.image G3.image_square
    (HomogeneousLangFiberProductActionR8.normalToN N B
      (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))
    (lowerToB N B m) (G3.inner (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))

def originalTranslation : (N × N.subgroupOf B) →* Aut (geometry N B G3).obj :=
  translationAction N B G3 (radicalOnLower N B G3) (imageOnLower N B G3)
    (radical_normalizes N B G3) (image_normalizes N B G3)

/-- The ordinary and radical clauses are universal on the same series;
the selected sign is combined with the radical shift sign natively. -/
theorem original_signed_normal_DL
    (hp : p.Prime) (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (series : Set (Irr (N.subgroupOf B)))
    (ordinary : Irr (N.subgroupOf B) → N → ℂ)
    (hOrdinary : ∀ beta ∈ series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (beta : _ → ℂ)=ordinary beta)
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (geometry N B G3) ell (originalTranslation N B G3))
        (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift *
          FiniteBimoduleContractionR8.contract
            (eulerTrace C D.source ell D.sourceAction) (beta : _ → ℂ) n)
    (chi : Irr N) (theta : Irr (N.subgroupOf B)) (htheta : theta ∈ series)
    (sign : ℕ) (hselected : ordinary theta=fun n => (-1 : ℂ)^sign*chi n) :
    ∃ totalSign : ℕ, FiniteBimoduleContractionR8.contract
      (eulerTrace C (geometry N B G3) ell (normalAction N B G3))
      (theta : _ → ℂ)=fun n => (-1 : ℂ)^totalSign*chi n := by
  have hgeometry : eulerTrace C D.source ell D.sourceAction=
      eulerTrace C D.target ell D.targetAction := by
    funext x
    exact CompactSupportEquivariantContextR9.comparison hp C hSupport hIso ell D x
  have hnormal : normalAction N B G3=originalTranslation N B G3 := by
    apply MonoidHom.ext
    exact original_normal_translation N B G3 (radicalOnLower N B G3) (imageOnLower N B G3)
      (radical_normalizes N B G3) (image_normalizes N B G3)
  obtain ⟨shift,hshift⟩ := hRadical theta htheta
  rw [hgeometry,hOrdinary theta htheta,hselected] at hshift
  refine ⟨shift+sign,?_⟩
  rw [hnormal,hshift]
  funext n
  simp only [pow_add,mul_assoc]

set_option pp.maxSteps 20000 in
#check original_signed_normal_DL
end Feit.TrialityOriginalNormalDLR50
