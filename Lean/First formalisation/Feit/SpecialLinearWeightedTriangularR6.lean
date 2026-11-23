import Feit.GeneralLinearWeightedFlagR6
import Feit.GeneralLinearCentralizerDeterminantR6

/-! The original determinant-one weighted triangular subgroup over every
commutative ring. Its actual diagonal-block projection splits, and the strict
kernel is concretely unipotent. No radical-maximality assertion is made. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightedTriangularR6
open Matrix GeneralLinearWeightedTriangularR6 SpecialLinearWeightBlocksR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def specialTriangularGroup : Subgroup (SpecialLinearGroup I A) :=
  (triangularGroup I w A).comap SpecialLinearGroup.toGL

theorem mem_specialTriangularGroup (g : SpecialLinearGroup I A) :
    g∈specialTriangularGroup I w A ↔ ∀ i j,w i<w j → g.val i j=0 :=
  mem_triangularGroup I w A (SpecialLinearGroup.toGL g)

def specialInclusion : specialTriangularGroup I w A →* triangularGroup I w A where
  toFun g := ⟨SpecialLinearGroup.toGL g.val,g.property⟩
  map_one' := Subtype.ext (map_one SpecialLinearGroup.toGL)
  map_mul' g h := Subtype.ext (map_mul SpecialLinearGroup.toGL g.val h.val)

theorem specialInclusion_injective : Function.Injective (specialInclusion I w A) := by
  intro g h he
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  exact congrArg Subtype.val he

def determinant : triangularGroup I w A →* Aˣ :=
  GeneralLinearGroup.det.comp (triangularGroup I w A).subtype

theorem determinant_ker : (determinant I w A).ker=(specialInclusion I w A).range := by
  ext g
  change determinant I w A g=1 ↔ ∃ h,specialInclusion I w A h=g
  constructor
  · intro hg
    let s : SpecialLinearGroup I A := ⟨g.val.val,congrArg Units.val hg⟩
    have hs : SpecialLinearGroup.toGL s=g.val := Units.ext rfl
    have hm : s∈specialTriangularGroup I w A := by
      change SpecialLinearGroup.toGL s∈triangularGroup I w A
      rw [hs]
      exact g.property
    exact ⟨⟨s,hm⟩,Subtype.ext hs⟩
  · rintro ⟨s,rfl⟩
    exact Units.ext s.val.property

def projection : specialTriangularGroup I w A →* specialCentralizer I w A where
  toFun g :=
    let c := GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A g)
    ⟨⟨c.val.val,by
        exact (congrArg Units.val (projection_det I w A (specialInclusion I w A g))).trans
          g.val.property⟩,by
      apply (mem_specialCentralizer I w A _).mpr
      exact (GeneralLinearWeightCentralizerR6.mem_centralizer I w A c.val).mp c.property⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun c : GeneralLinearWeightCentralizerR6.centralizer I w A => c.val.val)
      (by rw [map_one,map_one] :
        GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A 1)=1)
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun c : GeneralLinearWeightCentralizerR6.centralizer I w A => c.val.val)
      (by rw [map_mul,map_mul] :
        GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A (g*h))=
          GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A g)*
          GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A h))

theorem projection_toGL (g : specialTriangularGroup I w A) :
    GeneralLinearCentralizerDeterminantR6.specialInclusion I w A (projection I w A g)=
      GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A g) :=
  Subtype.ext (Units.ext rfl)

theorem projection_val (g : specialTriangularGroup I w A) :
    (projection I w A g).val.val=diagonalPart I w A g.val.val := rfl

def inclusion : specialCentralizer I w A →* specialTriangularGroup I w A :=
  Subgroup.inclusion (by
    intro g hg
    exact GeneralLinearWeightedTriangularR6.centralizer_le I w A hg)

theorem projection_inclusion (g : specialCentralizer I w A) :
    projection I w A (inclusion I w A g)=g := by
  apply GeneralLinearCentralizerDeterminantR6.specialInclusion_injective I w A
  rw [projection_toGL]
  exact GeneralLinearWeightedTriangularR6.projection_inclusion I w A
    (GeneralLinearCentralizerDeterminantR6.specialInclusion I w A g)

theorem projection_surjective : Function.Surjective (projection I w A) :=
  fun g => ⟨inclusion I w A g,projection_inclusion I w A g⟩

def strictKernel : Subgroup (specialTriangularGroup I w A) := (projection I w A).ker

instance strictKernel_normal : (strictKernel I w A).Normal := by
  unfold strictKernel
  infer_instance

theorem strict_isNilpotent (g : strictKernel I w A) : IsNilpotent (g.val.val.val-1) := by
  have h : specialInclusion I w A g.val∈GeneralLinearWeightedTriangularR6.strictKernel I w A := by
    change GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A g.val)=1
    rw [← projection_toGL,g.property,map_one]
  exact GeneralLinearWeightedTriangularR6.strict_isNilpotent I w A ⟨specialInclusion I w A g.val,h⟩

def strictPart (g : specialTriangularGroup I w A) : strictKernel I w A :=
  ⟨g*(inclusion I w A (projection I w A g))⁻¹,by
    change projection I w A (g*(inclusion I w A (projection I w A g))⁻¹)=1
    rw [map_mul,map_inv,projection_inclusion,mul_inv_cancel]⟩

theorem strict_diagonal_factor (g : specialTriangularGroup I w A) :
    (strictPart I w A g).val*inclusion I w A (projection I w A g)=g := by
  change (g*(inclusion I w A (projection I w A g))⁻¹)*inclusion I w A (projection I w A g)=g
  group

theorem factor_unique (g : specialTriangularGroup I w A) (u : strictKernel I w A)
    (c : specialCentralizer I w A) (h : u.val*inclusion I w A c=g) :
    c=projection I w A g ∧ u=strictPart I w A g := by
  have hc : c=projection I w A g := by
    rw [← h,map_mul,projection_inclusion,u.property,one_mul]
  refine ⟨hc,?_⟩
  apply Subtype.ext
  change u.val=g*(inclusion I w A (projection I w A g))⁻¹
  rw [← hc,← h]
  group

theorem mem_iff_flag_stabilizer (g : SpecialLinearGroup I A) :
    g∈specialTriangularGroup I w A ↔ ∀ t,
      (fun x => g.val*ᵥx) '' (GeneralLinearWeightedFlagR6.flagSpace I w A t:Set (I → A))=
        GeneralLinearWeightedFlagR6.flagSpace I w A t :=
  GeneralLinearWeightedFlagR6.mem_iff_flag_stabilizer I w A (SpecialLinearGroup.toGL g)

variable {A} {B : Type*} [CommRing B]

def specialMap (f : A →+* B) : specialTriangularGroup I w A →* specialTriangularGroup I w B where
  toFun g := ⟨SpecialLinearGroup.map f g.val,by
    apply (mem_specialTriangularGroup I w B _).mpr
    intro i j hij
    change f (g.val.val i j)=0
    rw [(mem_specialTriangularGroup I w A g.val).mp g.property i j hij,map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

theorem projection_natural (f : A →+* B) (g : specialTriangularGroup I w A) :
    projection I w B (specialMap I w f g)=
      SpecialLinearWeightBlocksR6.specialMap I w f (projection I w A g) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change (if w i=w j then f (g.val.val i j) else 0)=f (if w i=w j then g.val.val i j else 0)
  by_cases hij:w i=w j <;> simp [hij]

theorem inclusion_natural (f : A →+* B) (g : specialCentralizer I w A) :
    specialMap I w f (inclusion I w A g)=
      inclusion I w B (SpecialLinearWeightBlocksR6.specialMap I w f g) := rfl

end Feit.SpecialLinearWeightedTriangularR6
