import Feit.SpecialLinearWeightBlocksR6
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A literal one-coordinate diagonal section of determinant inside the
universal Laurent centralizer. It gives the actual GL=SL*centralizer cover
and the quotient by its original determinant-one subgroup over every
commutative ring. A coordinate is needed only for the section/cover/quotient;
no Lang theorem, rational descent or scheme Levi claim is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerDeterminantR6
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def determinant : centralizer I w A →* Aˣ :=
  GeneralLinearGroup.det.comp (centralizer I w A).subtype

def diagonalUnit (i₀ : I) (u : Aˣ) : GeneralLinearGroup I A where
  val := Matrix.diagonal (fun i => if i=i₀ then (u:A) else 1)
  inv := Matrix.diagonal (fun i => if i=i₀ then (↑u⁻¹:A) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]
    funext i
    split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]
    funext i
    split_ifs <;> simp

theorem diagonal_mem (i₀ : I) (u : Aˣ) : diagonalUnit I A i₀ u∈centralizer I w A := by
  apply (mem_centralizer I w A _).mpr
  intro i j hij
  have hne : i≠j := fun h => hij (congrArg w h)
  exact Matrix.diagonal_apply_ne _ hne

def determinantSection (i₀ : I) : Aˣ →* centralizer I w A where
  toFun u := ⟨diagonalUnit I A i₀ u,diagonal_mem I w A i₀ u⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [diagonalUnit,Matrix.diagonal_apply,Matrix.one_apply]
  map_mul' u v := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.diagonal _=Matrix.diagonal _*Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp

theorem determinant_section (i₀ : I) (u : Aˣ) :
    determinant I w A (determinantSection I w A i₀ u)=u := by
  apply Units.ext
  change (Matrix.diagonal (fun i => if i=i₀ then (u:A) else 1)).det=(u:A)
  simp [Matrix.det_diagonal]

theorem determinant_surjective (i₀ : I) : Function.Surjective (determinant I w A) :=
  fun u => ⟨determinantSection I w A i₀ u,determinant_section I w A i₀ u⟩

/-- The original SL inclusion, restricted to its literal centralizer. -/
def specialInclusion : specialCentralizer I w A →* centralizer I w A where
  toFun g := ⟨SpecialLinearGroup.toGL g.val,g.property⟩
  map_one' := Subtype.ext (map_one SpecialLinearGroup.toGL)
  map_mul' g h := Subtype.ext (map_mul SpecialLinearGroup.toGL g.val h.val)

theorem specialInclusion_injective : Function.Injective (specialInclusion I w A) := by
  intro g h he
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  exact congrArg Subtype.val he

theorem determinant_ker : (determinant I w A).ker=(specialInclusion I w A).range := by
  ext g
  change determinant I w A g=1 ↔ ∃ h,specialInclusion I w A h=g
  constructor
  · intro hg
    let s : SpecialLinearGroup I A := ⟨g.val.val,congrArg Units.val hg⟩
    have hs : SpecialLinearGroup.toGL s=g.val := Units.ext rfl
    have hm : s∈specialCentralizer I w A := by
      change SpecialLinearGroup.toGL s∈centralizer I w A
      rw [hs]
      exact g.property
    exact ⟨⟨s,hm⟩,Subtype.ext hs⟩
  · rintro ⟨s,rfl⟩
    exact Units.ext s.val.property

instance specialRange_normal : ((specialInclusion I w A).range).Normal := by
  rw [← determinant_ker]
  infer_instance

def quotientEquiv (i₀ : I) :
    centralizer I w A ⧸ (specialInclusion I w A).range ≃* Aˣ :=
  (QuotientGroup.quotientMulEquivOfEq (determinant_ker I w A).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (determinant I w A)
      (determinant_surjective I w A i₀))

theorem quotientEquiv_mk (i₀ : I) (g : centralizer I w A) :
    quotientEquiv I w A i₀ (QuotientGroup.mk' (specialInclusion I w A).range g)=
      GeneralLinearGroup.det g.val := rfl

theorem exists_special_centralizer_factor (i₀ : I) (g : GeneralLinearGroup I A) :
    ∃ s : SpecialLinearGroup I A,∃ c : centralizer I w A,
      SpecialLinearGroup.toGL s*c.val=g := by
  let c := determinantSection I w A i₀ (GeneralLinearGroup.det g)
  have hc : GeneralLinearGroup.det c.val=GeneralLinearGroup.det g :=
    determinant_section I w A i₀ (GeneralLinearGroup.det g)
  have hd : GeneralLinearGroup.det (g*c.val⁻¹)=1 := by
    rw [map_mul,map_inv,hc,mul_inv_cancel]
  let s : SpecialLinearGroup I A := ⟨(g*c.val⁻¹).val,congrArg Units.val hd⟩
  have hs : SpecialLinearGroup.toGL s=g*c.val⁻¹ := Units.ext rfl
  refine ⟨s,c,?_⟩
  rw [hs,inv_mul_cancel_right]

variable {A} {B : Type*} [CommRing B]

theorem section_natural (f : A →+* B) (i₀ : I) (u : Aˣ) :
    GeneralLinearWeightCentralizerR6.map I w f (determinantSection I w A i₀ u)=
      determinantSection I w B i₀ (Units.map f.toMonoidHom u) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i=i₀ <;> simp [determinantSection,diagonalUnit,hi,GeneralLinearWeightCentralizerR6.map,
      GeneralLinearGroup.map]
  · simp [determinantSection,diagonalUnit,hij,GeneralLinearWeightCentralizerR6.map,GeneralLinearGroup.map]

end Feit.GeneralLinearCentralizerDeterminantR6
