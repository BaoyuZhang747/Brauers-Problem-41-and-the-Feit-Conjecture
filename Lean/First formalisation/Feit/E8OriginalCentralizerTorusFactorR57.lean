import Feit.E8OriginalCentralizerTransportR56

/-! The original algebraic torus, conjugated by the SAME b, factors into
the GIVEN full scheme centralizer. Its commutativity is used on the test
scheme D.X, and the existing closed group-scheme factor supplies the map.
No pointwise-to-scheme inference, independently selected centralizer or
Lang witness is used. Maximal-torus and root-datum interpretation remain
separate original applicability obligations. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalCentralizerTorusFactorR57
open AlgebraicSchemeActionR8 ConnectedCentralizerFiniteModelStatementR56

/-- Construct the actual closed torus inclusion into the same prescribed
centralizer, retaining its exact original ambient conjugation square. -/
theorem exists_original_torus_factor
    (K : Type) [Field K]
    (G D H : Grp (Over (Spec (CommRingCat.of K))))
    [IsCommMonObj D.X]
    (j : D ⟶ G) (hj : IsClosedImmersion j.hom.hom.left)
    (s : base K ⟶ D.X) (b : base K ⟶ G.X)
    (i : H ⟶ G) (hi : IsClosedImmersion i.hom.hom.left)
    (hc : IsCentralizer K G H
      ((s ≫ j.hom.hom) ≫
        (GroupSchemeImageNormalizerR8.innerIso K G b).hom.hom.hom) i) :
    ∃ q : D ⟶ H, IsClosedImmersion q.hom.hom.left ∧
      q ≫ i = j ≫ (GroupSchemeImageNormalizerR8.innerIso K G b).hom := by
  let a := GroupSchemeImageNormalizerR8.innerIso K G b
  let f : D ⟶ G := j ≫ a.hom
  let post : (D.X ⟶ D.X) →* (D.X ⟶ G.X) :=
    { toFun := fun x => x ≫ f.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun x y => MonObj.mul_comp x y _ }
  have hcomm : Commute (𝟙 D.X) (baseMap K D.X ≫ s) := Commute.all _ _
  have hcomm' := hcomm.map post
  change Commute ((𝟙 D.X) ≫ f.hom.hom)
    ((baseMap K D.X ≫ s) ≫ f.hom.hom) at hcomm'
  simp only [Category.id_comp, Category.assoc] at hcomm'
  have hs : s ≫ f.hom.hom = (s ≫ j.hom.hom) ≫ a.hom.hom.hom :=
    (Category.assoc _ _ _).symm
  rw [hs] at hcomm'
  obtain ⟨g, hg, _⟩ := (hc D.X f.hom.hom).mp hcomm'
  have hk : i.hom.hom.left.ker ≤ f.hom.hom.left.ker := by
    have hleft := congrArg (fun x => x.left) hg
    change g.left ≫ i.hom.hom.left = f.hom.hom.left at hleft
    rw [← hleft]
    exact Scheme.Hom.le_ker_comp g.left i.hom.hom.left
  let q : D ⟶ H := ClosedGroupSchemeFactorR8.lift K i f hi hk
  have hq : q ≫ i = f := ClosedGroupSchemeFactorR8.lift_fac K i f hi hk
  letI := hi
  letI := hj
  let aScheme : G.X.left ≅ G.X.left :=
    { hom := a.hom.hom.hom.left
      inv := a.inv.hom.hom.left
      hom_inv_id := congrArg (fun x : G ⟶ G => x.hom.hom.left) a.hom_inv_id
      inv_hom_id := congrArg (fun x : G ⟶ G => x.hom.hom.left) a.inv_hom_id }
  letI : IsIso a.hom.hom.hom.left := aScheme.isIso_hom
  have hclosed : IsClosedImmersion f.hom.hom.left := by
    change IsClosedImmersion (j.hom.hom.left ≫ a.hom.hom.hom.left)
    infer_instance
  letI : IsClosedImmersion (q.hom.hom.left ≫ i.hom.hom.left) := by
    have he := congrArg (fun x : D ⟶ G => x.hom.hom.left) hq
    change q.hom.hom.left ≫ i.hom.hom.left = f.hom.hom.left at he
    rw [he]
    exact hclosed
  exact ⟨q, IsClosedImmersion.of_comp_isClosedImmersion
    q.hom.hom.left i.hom.hom.left, hq⟩

end Feit.E8OriginalCentralizerTorusFactorR57
