import Feit.HomogeneousQuotientFiniteProductR8

/-! The scheme-theoretic intersection of finite product subgroups is
the finite product of the full scheme-theoretic intersections. The maps
are constructed in group schemes, retaining nonreduced structure. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeFiniteProductIntersectionR8
open HomogeneousQuotientFiniteProductR8
variable (k D : Type) [Field k] [Fintype D]
variable (G H J : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d) (j : ∀d,J d ⟶ G d)

def comparison : pullback (inclusion k D G H i) (inclusion k D G J j) ⟶
    ∏ᶜ (fun d=>pullback (i d) (j d)) :=
  Pi.lift (fun d=>pullback.lift
    (pullback.fst _ _ ≫ Pi.π H d) (pullback.snd _ _ ≫ Pi.π J d) (by
      have h := congrArg (fun f=>f ≫ Pi.π G d)
        (pullback.condition (f:=inclusion k D G H i) (g:=inclusion k D G J j))
      simpa only [Category.assoc,inclusion_projection] using h))

def inverse : (∏ᶜ fun d=>pullback (i d) (j d)) ⟶
    pullback (inclusion k D G H i) (inclusion k D G J j) :=
  pullback.lift
    (Pi.lift (fun d=>Pi.π (fun d=>pullback (i d) (j d)) d ≫ pullback.fst _ _))
    (Pi.lift (fun d=>Pi.π (fun d=>pullback (i d) (j d)) d ≫ pullback.snd _ _)) (by
      apply Pi.hom_ext
      intro d
      simp only [Category.assoc,inclusion_projection,Pi.lift_π_assoc]
      rw [pullback.condition])

theorem comparison_first (d : D) :
    comparison k D G H J i j ≫ Pi.π (fun d=>pullback (i d) (j d)) d ≫
      pullback.fst (i d) (j d)=pullback.fst _ _ ≫ Pi.π H d := by
  simp only [comparison,Pi.lift_π_assoc,pullback.lift_fst]

theorem comparison_second (d : D) :
    comparison k D G H J i j ≫ Pi.π (fun d=>pullback (i d) (j d)) d ≫
      pullback.snd (i d) (j d)=pullback.snd _ _ ≫ Pi.π J d := by
  simp only [comparison,Pi.lift_π_assoc,pullback.lift_snd]

theorem inverse_first (d : D) :
    inverse k D G H J i j ≫ pullback.fst _ _ ≫ Pi.π H d=
      Pi.π (fun d=>pullback (i d) (j d)) d ≫ pullback.fst _ _ := by
  simp only [inverse,pullback.lift_fst_assoc,Pi.lift_π]

theorem inverse_second (d : D) :
    inverse k D G H J i j ≫ pullback.snd _ _ ≫ Pi.π J d=
      Pi.π (fun d=>pullback (i d) (j d)) d ≫ pullback.snd _ _ := by
  simp only [inverse,pullback.lift_snd_assoc,Pi.lift_π]

def productIso : pullback (inclusion k D G H i) (inclusion k D G J j) ≅
    ∏ᶜ (fun d=>pullback (i d) (j d)) where
  hom := comparison k D G H J i j
  inv := inverse k D G H J i j
  hom_inv_id := by
    apply pullback.hom_ext
    · apply Pi.hom_ext
      intro d
      simp only [Category.assoc,inverse_first,comparison_first,Category.id_comp]
    · apply Pi.hom_ext
      intro d
      simp only [Category.assoc,inverse_second,comparison_second,Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro d
    apply pullback.hom_ext
    · simp only [Category.assoc,comparison_first,inverse_first,Category.id_comp]
    · simp only [Category.assoc,comparison_second,inverse_second,Category.id_comp]

theorem inclusion_square :
    (productIso k D G H J i j).hom ≫
      inclusion k D G (fun d=>pullback (i d) (j d))
        (fun d=>pullback.fst (i d) (j d) ≫ i d)=
      pullback.fst _ _ ≫ inclusion k D G H i := by
  apply Pi.hom_ext
  intro d
  simp only [Category.assoc,inclusion_projection,productIso]
  have h := congrArg (fun f=>f ≫ i d) (comparison_first k D G H J i j d)
  simpa only [Category.assoc] using h

end Feit.GroupSchemeFiniteProductIntersectionR8
