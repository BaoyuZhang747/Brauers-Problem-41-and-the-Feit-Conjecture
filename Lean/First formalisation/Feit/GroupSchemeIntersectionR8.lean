import Feit.ImportedCategoryTheoryMonoidalCartesianGrpLimitsR8
import Feit.OverPullbacksR8
import Feit.AlgebraicHomogeneousQuotientStatementR8

/-! The actual scheme-theoretic intersection of two closed group inclusions.
It is the pullback in group objects, whose underlying scheme is the literal
scheme pullback. All point factorization statements hold for every scheme
over the base, and retain nonreduced structure.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeIntersectionR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))}
  (i : H ⟶ G) (j : J ⟶ G)

def group : Grp (Over (Spec (CommRingCat.of k))) := pullback i j

def first : group k i j ⟶ H := pullback.fst i j
def second : group k i j ⟶ J := pullback.snd i j
def inclusion : group k i j ⟶ G := first k i j ≫ i

theorem inclusion_second : inclusion k i j = second k i j ≫ j :=
  pullback.condition

def overIso : (group k i j).X ≅ pullback i.hom.hom j.hom.hom :=
  PreservesPullback.iso (Grp.forget (Over (Spec (CommRingCat.of k)))) i j

theorem overIso_first : (overIso k i j).hom ≫ pullback.fst i.hom.hom j.hom.hom =
    (first k i j).hom.hom :=
  PreservesPullback.iso_hom_fst (Grp.forget (Over (Spec (CommRingCat.of k)))) i j

theorem overIso_second : (overIso k i j).hom ≫ pullback.snd i.hom.hom j.hom.hom =
    (second k i j).hom.hom :=
  PreservesPullback.iso_hom_snd (Grp.forget (Over (Spec (CommRingCat.of k)))) i j

def schemeIso : (group k i j).X.left ≅ pullback i.hom.hom.left j.hom.hom.left :=
  (Over.forget (Spec (CommRingCat.of k))).mapIso (overIso k i j) ≪≫
    OverPullbacksR8.comparison _ i.hom.hom j.hom.hom

theorem schemeIso_first : (schemeIso k i j).hom ≫
    pullback.fst i.hom.hom.left j.hom.hom.left = (first k i j).hom.hom.left := by
  change (overIso k i j).hom.left ≫
    (OverPullbacksR8.comparison _ i.hom.hom j.hom.hom).hom ≫
      pullback.fst i.hom.hom.left j.hom.hom.left = _
  rw [OverPullbacksR8.comparison_first]
  exact congrArg (fun f => f.left) (overIso_first k i j)

theorem schemeIso_second : (schemeIso k i j).hom ≫
    pullback.snd i.hom.hom.left j.hom.hom.left = (second k i j).hom.hom.left := by
  change (overIso k i j).hom.left ≫
    (OverPullbacksR8.comparison _ i.hom.hom j.hom.hom).hom ≫
      pullback.snd i.hom.hom.left j.hom.hom.left = _
  rw [OverPullbacksR8.comparison_second]
  exact congrArg (fun f => f.left) (overIso_second k i j)

def pointLift (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ H.X) (b : T ⟶ J.X)
    (hab : a ≫ i.hom.hom = b ≫ j.hom.hom) : T ⟶ (group k i j).X :=
  pullback.lift a b hab ≫ (overIso k i j).inv

theorem pointLift_first (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ H.X)
    (b : T ⟶ J.X) (hab : a ≫ i.hom.hom = b ≫ j.hom.hom) :
    pointLift k i j T a b hab ≫ (first k i j).hom.hom = a := by
  rw [← overIso_first]
  simp only [pointLift, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

theorem pointLift_second (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ H.X)
    (b : T ⟶ J.X) (hab : a ≫ i.hom.hom = b ≫ j.hom.hom) :
    pointLift k i j T a b hab ≫ (second k i j).hom.hom = b := by
  rw [← overIso_second]
  simp only [pointLift, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]

theorem point_hom_ext (T : Over (Spec (CommRingCat.of k)))
    (a b : T ⟶ (group k i j).X)
    (hf : a ≫ (first k i j).hom.hom = b ≫ (first k i j).hom.hom)
    (hs : a ≫ (second k i j).hom.hom = b ≫ (second k i j).hom.hom) : a = b := by
  apply (cancel_mono (overIso k i j).hom).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc, overIso_first] using hf
  · simpa only [Category.assoc, overIso_second] using hs

theorem factorization_iff (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    ((∃ a : T ⟶ H.X, a ≫ i.hom.hom = g) ∧
      (∃ b : T ⟶ J.X, b ≫ j.hom.hom = g)) ↔
      ∃! x : T ⟶ (group k i j).X, x ≫ (inclusion k i j).hom.hom = g := by
  letI := hi
  letI := hj
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  letI : Mono j.hom.hom := Over.mono_of_mono_left j.hom.hom
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let x := pointLift k i j T a b (ha.trans hb.symm)
    have hx : x ≫ (inclusion k i j).hom.hom = g := by
      change x ≫ ((first k i j).hom.hom ≫ i.hom.hom) = g
      rw [← Category.assoc, pointLift_first]
      exact ha
    refine ⟨x,hx,?_⟩
    intro y hy
    apply point_hom_ext k i j T
    · apply (cancel_mono i.hom.hom).mp
      simpa only [inclusion, Grp.comp_hom_hom, Category.assoc] using hy.trans hx.symm
    · apply (cancel_mono j.hom.hom).mp
      have hy' := hy
      have hx' := hx
      rw [inclusion_second] at hy' hx'
      simpa only [Grp.comp_hom_hom, Category.assoc] using hy'.trans hx'.symm
  · rintro ⟨x,hx,_⟩
    constructor
    · refine ⟨x ≫ (first k i j).hom.hom,?_⟩
      simpa only [inclusion, Grp.comp_hom_hom, Category.assoc] using hx
    · refine ⟨x ≫ (second k i j).hom.hom,?_⟩
      rw [inclusion_second] at hx
      simpa only [Grp.comp_hom_hom, Category.assoc] using hx

theorem inclusion_isClosedImmersion (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left) :
    IsClosedImmersion (inclusion k i j).hom.hom.left := by
  letI := hi
  letI := hj
  have he : (inclusion k i j).hom.hom.left =
      (schemeIso k i j).hom ≫ pullback.fst i.hom.hom.left j.hom.hom.left ≫
        i.hom.hom.left := by
    rw [← Category.assoc, schemeIso_first]
    rfl
  rw [he]
  infer_instance

theorem isAffine (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left) (hG : IsAffine G.X.left) :
    IsAffine (group k i j).X.left := by
  letI := hG
  letI := inclusion_isClosedImmersion k i j hi hj
  exact isAffine_of_isAffineHom (inclusion k i j).hom.hom.left

theorem locallyOfFiniteType (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left) (hG : LocallyOfFiniteType G.X.hom) :
    LocallyOfFiniteType (group k i j).X.hom := by
  letI := hG
  letI := inclusion_isClosedImmersion k i j hi hj
  rw [← (inclusion k i j).hom.hom.w]
  infer_instance

theorem quasiCompact (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left) (hG : QuasiCompact G.X.hom) :
    QuasiCompact (group k i j).X.hom := by
  letI := hG
  letI := inclusion_isClosedImmersion k i j hi hj
  rw [← (inclusion k i j).hom.hom.w]
  infer_instance

end Feit.GroupSchemeIntersectionR8
