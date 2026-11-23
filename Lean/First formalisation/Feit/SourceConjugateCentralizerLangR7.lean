import Feit.SourceLinearCentralizerLangR7
import Feit.SourceUnitaryCentralizerLangR7
import Feit.SourceLinearFixedReindexR6
import Feit.SourceUnitaryFixedReindexR6

/-! The SAME original Lang matrix h and multiplicity-index reindexing
transport the actual determinant-one centralizer into the original rank.
The standard q/inverse-q Frobenius restriction is proved on this literal
image, then its Lang surjectivity follows from the explicit cycle-field
instances. No equivariance square, replacement h, or new input is supplied. -/

noncomputable section
open scoped Classical

namespace Feit.SourceConjugateCentralizerLangR7.Linear
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SpecialLinearWeightBlocksR6
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7 InnerTwistFixedCoordinatesR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "E" => SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "F₀" => FiniteClassicalLangStatementR6.linearFrobenius F L n

def coordinate (h : GeneralLinearGroup (Fin n) L) : GeneralLinearGroup S L ≃* GeneralLinearGroup (Fin n) L :=
  (SourceLinearFixedReindexR6.reindexGL F L d n lam).trans (MulAut.conj h)

def image (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) : Subgroup (GeneralLinearGroup (Fin n) L) :=
  (specialCentralizer S w L).map
    ((coordinate F L d n lam h).toMonoidHom.comp SpecialLinearGroup.toGL)

def imageEquiv (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) : specialCentralizer S w L ≃* image F L d n lam w h :=
  (specialCentralizer S w L).equivMapOfInjective
    ((coordinate F L d n lam h).toMonoidHom.comp SpecialLinearGroup.toGL)
    ((coordinate F L d n lam h).injective.comp SpecialLinearGroup.toGL_injective)

theorem imageEquiv_val (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (g : specialCentralizer S w L) :
    (imageEquiv F L d n lam w h g).val=
      h*SourceLinearFixedReindexR6.reindexGL F L d n lam (SpecialLinearGroup.toGL g.val)*h⁻¹ := rfl


def imageAction (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) : MulAut (image F L d n lam w h) :=
  (((imageEquiv F L d n lam w h).symm.trans
    (SourceLinearCentralizerLangR7.sourceAction F L d n lam w hw)).trans
      (imageEquiv F L d n lam w h))

theorem imageAction_equiv (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (g : specialCentralizer S w L) :
    imageAction F L d n lam w h hw (imageEquiv F L d n lam w h g)=
      imageEquiv F L d n lam w h (SourceLinearCentralizerLangR7.sourceAction F L d n lam w hw g) := by
  simp only [imageAction,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]


theorem imageAction_val (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceLinearFixedReindexR6.permutation F L d n lam) (g : image F L d n lam w h) :
    (imageAction F L d n lam w h hw g).val=F₀ g.val := by
  obtain ⟨s,rfl⟩ := (imageEquiv F L d n lam w h).surjective g
  rw [imageAction_equiv,imageEquiv_val,imageEquiv_val,
    SourceLinearCentralizerLangR7.sourceAction_toGL,SourceLinearFixedReindexR6.reindexGL_corrected,
    conjugation_intertwines F₀ (SourceLinearFixedReindexR6.permutation F L d n lam) h hEquation]

theorem preserves_image (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceLinearFixedReindexR6.permutation F L d n lam) (g : GeneralLinearGroup (Fin n) L) :
    F₀ g∈image F L d n lam w h ↔ g∈image F L d n lam w h := by
  constructor
  · intro hg
    obtain ⟨u,hu⟩ := (imageAction F L d n lam w h hw).surjective ⟨F₀ g,hg⟩
    have hv := congrArg Subtype.val hu
    rw [imageAction_val F L d n lam w h hw hEquation] at hv
    exact ((F₀).injective hv) ▸ u.property
  · intro hg
    have hp := (imageAction F L d n lam w h hw ⟨g,hg⟩).property
    rwa [imageAction_val F L d n lam w h hw hEquation] at hp

def standardAction (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (hEquation : h⁻¹*F₀ h=SourceLinearFixedReindexR6.permutation F L d n lam) :
    MulAut (image F L d n lam w h) where
  toFun g := ⟨F₀ g.val,(preserves_image F L d n lam w h hw hEquation g.val).mpr g.property⟩
  invFun g := ⟨(F₀).symm g.val,by
    apply (preserves_image F L d n lam w h hw hEquation _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((F₀).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((F₀).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul F₀ g.val k.val)

theorem standardAction_val (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceLinearFixedReindexR6.permutation F L d n lam) (g : image F L d n lam w h) :
    (standardAction F L d n lam w h hw hEquation g).val=F₀ g.val := rfl

theorem standardAction_equiv (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceLinearFixedReindexR6.permutation F L d n lam) (g : specialCentralizer S w L) :
    standardAction F L d n lam w h hw hEquation (imageEquiv F L d n lam w h g)=
      imageEquiv F L d n lam w h (SourceLinearCentralizerLangR7.sourceAction F L d n lam w hw g) := by
  rw [← imageAction_equiv]
  apply Subtype.ext
  exact (imageAction_val F L d n lam w h hw hEquation _).symm

theorem lang (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceLinearFixedReindexR6.permutation F L d n lam) (hn : 0<n)
    (hLang : ∀ o : Orbits S w E hw,
      letI : Finite (field F L (length S w E hw o)) := finite F L _ (length_pos S w E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S w E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S w E hw o))
      LinearStatement (field F L (length S w E hw o)) L)
    : Function.Surjective (fun x : image F L d n lam w h =>
      x⁻¹*standardAction F L d n lam w h hw hEquation x) :=
  LangFixedTransporterR3.lang_surjective_of_equivariant_equiv
    (standardAction F L d n lam w h hw hEquation)
    (SourceLinearCentralizerLangR7.sourceAction F L d n lam w hw)
    (imageEquiv F L d n lam w h)
    (standardAction_equiv F L d n lam w h hw hEquation)
    (SourceLinearCentralizerLangR7.source_lang F L d n lam w hw hn hLang)

end Feit.SourceConjugateCentralizerLangR7.Linear

namespace Feit.SourceConjugateCentralizerLangR7.Unitary
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SpecialLinearWeightBlocksR6
open FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6
open WeightCycleProductCoordinatesR7 InnerTwistFixedCoordinatesR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "F₀" => StandardUnitaryFixedPointsR6.standardF F L n

def coordinate (h : GeneralLinearGroup (Fin n) L) : GeneralLinearGroup S L ≃* GeneralLinearGroup (Fin n) L :=
  (SourceUnitaryFixedReindexR6.reindexGL F L d n lam).trans (MulAut.conj h)

def image (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) : Subgroup (GeneralLinearGroup (Fin n) L) :=
  (specialCentralizer S w L).map
    ((coordinate F L d n lam h).toMonoidHom.comp SpecialLinearGroup.toGL)

def imageEquiv (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) : specialCentralizer S w L ≃* image F L d n lam w h :=
  (specialCentralizer S w L).equivMapOfInjective
    ((coordinate F L d n lam h).toMonoidHom.comp SpecialLinearGroup.toGL)
    ((coordinate F L d n lam h).injective.comp SpecialLinearGroup.toGL_injective)

theorem imageEquiv_val (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (g : specialCentralizer S w L) :
    (imageEquiv F L d n lam w h g).val=
      h*SourceUnitaryFixedReindexR6.reindexGL F L d n lam (SpecialLinearGroup.toGL g.val)*h⁻¹ := rfl


def imageAction (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) : MulAut (image F L d n lam w h) :=
  (((imageEquiv F L d n lam w h).symm.trans
    (SourceUnitaryCentralizerLangR7.sourceAction F L d n lam w hw)).trans
      (imageEquiv F L d n lam w h))

theorem imageAction_equiv (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (g : specialCentralizer S w L) :
    imageAction F L d n lam w h hw (imageEquiv F L d n lam w h g)=
      imageEquiv F L d n lam w h (SourceUnitaryCentralizerLangR7.sourceAction F L d n lam w hw g) := by
  simp only [imageAction,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]


theorem imageAction_val (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (g : image F L d n lam w h) :
    (imageAction F L d n lam w h hw g).val=F₀ g.val := by
  obtain ⟨s,rfl⟩ := (imageEquiv F L d n lam w h).surjective g
  rw [imageAction_equiv,imageEquiv_val,imageEquiv_val,
    SourceUnitaryCentralizerLangR7.sourceAction_toGL,SourceUnitaryFixedReindexR6.reindexGL_corrected,
    conjugation_intertwines F₀ (SourceUnitaryFixedReindexR6.permutation F L d n lam) h hEquation]

theorem preserves_image (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (g : GeneralLinearGroup (Fin n) L) :
    F₀ g∈image F L d n lam w h ↔ g∈image F L d n lam w h := by
  constructor
  · intro hg
    obtain ⟨u,hu⟩ := (imageAction F L d n lam w h hw).surjective ⟨F₀ g,hg⟩
    have hv := congrArg Subtype.val hu
    rw [imageAction_val F L d n lam w h hw hEquation] at hv
    exact ((F₀).injective hv) ▸ u.property
  · intro hg
    have hp := (imageAction F L d n lam w h hw ⟨g,hg⟩).property
    rwa [imageAction_val F L d n lam w h hw hEquation] at hp

def standardAction (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j)
    (hEquation : h⁻¹*F₀ h=SourceUnitaryFixedReindexR6.permutation F L d n lam) :
    MulAut (image F L d n lam w h) where
  toFun g := ⟨F₀ g.val,(preserves_image F L d n lam w h hw hEquation g.val).mpr g.property⟩
  invFun g := ⟨(F₀).symm g.val,by
    apply (preserves_image F L d n lam w h hw hEquation _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((F₀).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((F₀).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul F₀ g.val k.val)

theorem standardAction_val (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (g : image F L d n lam w h) :
    (standardAction F L d n lam w h hw hEquation g).val=F₀ g.val := rfl

theorem standardAction_equiv (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (g : specialCentralizer S w L) :
    standardAction F L d n lam w h hw hEquation (imageEquiv F L d n lam w h g)=
      imageEquiv F L d n lam w h (SourceUnitaryCentralizerLangR7.sourceAction F L d n lam w hw g) := by
  rw [← imageAction_equiv]
  apply Subtype.ext
  exact (imageAction_val F L d n lam w h hw hEquation _).symm

theorem lang (w : S → ℤ) (h : GeneralLinearGroup (Fin n) L) (hw : ∀ i j,w (E i)=w (E j) ↔ w i=w j) (hEquation : h⁻¹*F₀ h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (hn : 0<n)
    (hEven : ∀ o : Orbits S w E hw, Even (length S w E hw o) →
      letI : Finite (field F L (length S w E hw o)) := finite F L _ (length_pos S w E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S w E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S w E hw o))
      LinearStatement (field F L (length S w E hw o)) L)
    (hOdd : ∀ o : Orbits S w E hw, Odd (length S w E hw o) →
      letI : Finite (field F L (length S w E hw o)) := finite F L _ (length_pos S w E hw o)
      letI : Algebra.IsAlgebraic (field F L (length S w E hw o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length S w E hw o))
      UnitaryStatement (field F L (length S w E hw o)) L)
    : Function.Surjective (fun x : image F L d n lam w h =>
      x⁻¹*standardAction F L d n lam w h hw hEquation x) :=
  LangFixedTransporterR3.lang_surjective_of_equivariant_equiv
    (standardAction F L d n lam w h hw hEquation)
    (SourceUnitaryCentralizerLangR7.sourceAction F L d n lam w hw)
    (imageEquiv F L d n lam w h)
    (standardAction_equiv F L d n lam w h hw hEquation)
    (SourceUnitaryCentralizerLangR7.source_lang F L d n lam w hw hn hEven hOdd)

end Feit.SourceConjugateCentralizerLangR7.Unitary
