import Feit.GeneralLinearBlockDeterminantR6

/-! The actual special-linear centralizer of the universal Laurent
cocharacter is the kernel of the product of the actual block determinants.
This statement is natural over all commutative rings, retains every matrix
entry, and includes the empty index. No scheme-theoretic Levi assertion. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightBlocksR6
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearWeightBlocksR6
open GeneralLinearBlockDeterminantR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

/-- Literal pullback along the original special-linear inclusion. -/
def specialCentralizer : Subgroup (SpecialLinearGroup I A) :=
  (centralizer I w A).comap SpecialLinearGroup.toGL

theorem mem_specialCentralizer (g : SpecialLinearGroup I A) :
    g∈specialCentralizer I w A ↔ ∀ i j,w i≠w j → g.val i j=0 :=
  mem_centralizer I w A (SpecialLinearGroup.toGL g)

abbrev SpecialFactors := (productDet I w A).ker

def extractSpecial (g : specialCentralizer I w A) : SpecialFactors I w A :=
  ⟨centralizerEquiv I w A ⟨SpecialLinearGroup.toGL g.val,g.property⟩,by
    change productDet I w A (centralizerEquiv I w A
      ⟨SpecialLinearGroup.toGL g.val,g.property⟩)=1
    rw [← determinant_centralizerEquiv]
    exact Units.ext g.val.property⟩

def assembleSpecial (B : SpecialFactors I w A) : specialCentralizer I w A :=
  ⟨⟨(assembleUnit I w A B.val).val,by
      have h := (determinant_assemble I w A B.val).trans B.property
      exact congrArg Units.val h⟩,by
    change SpecialLinearGroup.toGL _∈centralizer I w A
    have he : SpecialLinearGroup.toGL
        (⟨(assembleUnit I w A B.val).val,by
          exact congrArg Units.val ((determinant_assemble I w A B.val).trans B.property)⟩:
          SpecialLinearGroup I A)=assembleUnit I w A B.val := Units.ext rfl
    rw [he]
    exact assemble_mem I w A B.val⟩

theorem assembleSpecial_toGL (B : SpecialFactors I w A) :
    SpecialLinearGroup.toGL (assembleSpecial I w A B).val=assembleUnit I w A B.val :=
  Units.ext rfl

theorem assemble_extract (g : specialCentralizer I w A) :
    assembleSpecial I w A (extractSpecial I w A g)=g := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun h : centralizer I w A => h.val.val)
    (assemble_factors I w A ⟨SpecialLinearGroup.toGL g.val,g.property⟩)

theorem extract_assemble (B : SpecialFactors I w A) :
    extractSpecial I w A (assembleSpecial I w A B)=B := by
  apply Subtype.ext
  change factorsHom I w A
    ⟨SpecialLinearGroup.toGL (assembleSpecial I w A B).val,_⟩=B.val
  have he : (⟨SpecialLinearGroup.toGL (assembleSpecial I w A B).val,
      (assembleSpecial I w A B).property⟩:centralizer I w A)=assembleHom I w A B.val :=
    Subtype.ext (assembleSpecial_toGL I w A B)
  rw [he,factors_assemble]

def blockEquiv : specialCentralizer I w A ≃* SpecialFactors I w A where
  toFun := extractSpecial I w A
  invFun := assembleSpecial I w A
  left_inv := assemble_extract I w A
  right_inv := extract_assemble I w A
  map_mul' g h := by
    apply Subtype.ext
    let x : centralizer I w A := ⟨SpecialLinearGroup.toGL g.val,g.property⟩
    let y : centralizer I w A := ⟨SpecialLinearGroup.toGL h.val,h.property⟩
    have he : (⟨SpecialLinearGroup.toGL (g*h).val,(g*h).property⟩:
        centralizer I w A)=x*y := Subtype.ext
      (map_mul SpecialLinearGroup.toGL g.val h.val)
    exact (congrArg (centralizerEquiv I w A) he).trans
      (map_mul (centralizerEquiv I w A) x y)

theorem blockEquiv_entry (g : specialCentralizer I w A)
    (a : Weight w) (i j : Fiber w a) :
    ((blockEquiv I w A g).val a).val i j=g.val.val i.val j.val := rfl

theorem blockEquiv_symm_toGL (B : SpecialFactors I w A) :
    SpecialLinearGroup.toGL ((blockEquiv I w A).symm B).val=assembleUnit I w A B.val :=
  assembleSpecial_toGL I w A B

variable {A} {B : Type*} [CommRing B]

def specialMap (f : A →+* B) : specialCentralizer I w A →* specialCentralizer I w B where
  toFun g := ⟨SpecialLinearGroup.map f g.val,by
    apply (mem_specialCentralizer I w B _).mpr
    intro i j hij
    change f (g.val.val i j)=0
    rw [(mem_specialCentralizer I w A g.val).mp g.property i j hij,map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

def specialFactorsMap (f : A →+* B) : SpecialFactors I w A →* SpecialFactors I w B where
  toFun g := ⟨factorsMap I w f g.val,by
    change productDet I w B (factorsMap I w f g.val)=1
    rw [productDet_map,g.property,map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

theorem blockEquiv_natural (f : A →+* B) (g : specialCentralizer I w A) :
    blockEquiv I w B (specialMap I w f g)=
      specialFactorsMap I w f (blockEquiv I w A g) := by
  apply Subtype.ext
  funext a
  apply Units.ext
  rfl

theorem assembleSpecial_natural (f : A →+* B) (g : SpecialFactors I w A) :
    specialMap I w f (assembleSpecial I w A g)=
      assembleSpecial I w B (specialFactorsMap I w f g) := by
  apply (blockEquiv I w B).injective
  rw [blockEquiv_natural]
  change specialFactorsMap I w f (extractSpecial I w A (assembleSpecial I w A g))=
    extractSpecial I w B (assembleSpecial I w B (specialFactorsMap I w f g))
  rw [extract_assemble,extract_assemble]

end Feit.SpecialLinearWeightBlocksR6
