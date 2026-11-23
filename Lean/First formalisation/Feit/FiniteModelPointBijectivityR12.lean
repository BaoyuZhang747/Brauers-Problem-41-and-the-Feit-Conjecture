import Feit.FiniteModelFrobeniusPointsR12
import Feit.BaseChangePointEquivalenceR12
import Feit.GroupSchemePointEndPowerR11

/-! The actual finite-model certificate forces bijectivity on algebraically
closed field points. The proof uses field Frobenius, the base-change point
correspondence and the SAME model isomorphism. No Lang input, algebraicity
of the field extension or inverse scheme Frobenius is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelPointBijectivityR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem bijective_of_positive_iterate {X : Type*} (f : X → X) (m : ℕ)
    (hm : 0 < m) (h : Function.Bijective (f^[m])) : Function.Bijective f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  constructor
  · intro x y hxy
    apply h.1
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]
  · intro y
    obtain ⟨x, hx⟩ := h.2 y
    refine ⟨f^[n] x, ?_⟩
    simpa only [Function.iterate_succ_apply'] using hx

theorem postcomp_conjugate_bijective {C : Type*} [Category C]
    {X Y Z : C} (e : X ≅ Y) (f : End X)
    (h : Function.Bijective (fun x : Z ⟶ X => x ≫ f)) :
    Function.Bijective (fun y : Z ⟶ Y => y ≫ (e.inv ≫ f ≫ e.hom)) := by
  let E := Iso.homCongr (Iso.refl Z) e
  have hh : Function.Bijective (fun y : Z ⟶ Y => E (E.symm y ≫ f)) :=
    E.bijective.comp (h.comp E.symm.bijective)
  have heq : (fun y : Z ⟶ Y => E (E.symm y ≫ f)) =
      (fun y : Z ⟶ Y => y ≫ (e.inv ≫ f ≫ e.hom)) := by
    funext y
    simp only [E, Iso.homCongr_symm, Iso.homCongr_apply, Iso.refl_inv,
      Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Category.id_comp, Category.assoc]
  exact heq ▸ hh

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L]

theorem point_bijective (G : Grp (Over (Spec (CommRingCat.of L))))
    (sigma : End G) (h : FiniteModelSteinbergR11.Domain F L G sigma) :
    Function.Bijective (pointEnd L sigma) := by
  rcases h with ⟨hft, hqc, hsep, hred, hconn, G0, f0, e,
    hft0, hqc0, hsep0, hfrob, m, d, hm, hd, hpower⟩
  let B := (Over.pullback (Spec.map
    (CommRingCat.ofHom (algebraMap F L)))).mapGrp
  have hb : Function.Bijective (pointEnd L (B.map f0)) :=
    BaseChangePointEquivalenceR12.bijective_of_model F L G0 f0
      (FiniteModelFrobeniusPointsR12.model_point_bijective F L G0 f0
        (hfrob (CommAlgCat.of F L)))
  have hfun : (pointEnd L (B.map f0))^[d] = pointEnd L (B.map (f0 ^ d)) := by
    funext x
    have hp := map_pow (Functor.mapEnd G0 B) f0 d
    have hi := GroupSchemePointEndPowerR11.iterate_apply L
      ((Functor.mapEnd G0 B) f0) d x
    rw [← hp] at hi
    exact hi
  have hbd : Function.Bijective (pointEnd L (B.map (f0 ^ d))) :=
    hfun ▸ hb.iterate d
  let e0 := (Grp.forget (Over (Spec (CommRingCat.of L)))).mapIso e
  have hc : Function.Bijective (fun x : base L ⟶ G.X =>
      x ≫ (e0.inv ≫ (B.map (f0 ^ d)).hom.hom ≫ e0.hom)) :=
    postcomp_conjugate_bijective e0 (B.map (f0 ^ d)).hom.hom hbd
  have hiter : (pointEnd L sigma)^[m] = (fun x : base L ⟶ G.X =>
      x ≫ (e0.inv ≫ (B.map (f0 ^ d)).hom.hom ≫ e0.hom)) := by
    funext x
    rw [GroupSchemePointEndPowerR11.iterate_apply, hpower]
    rfl
  exact bijective_of_positive_iterate (pointEnd L sigma) m hm (hiter.symm ▸ hc)

end Feit.FiniteModelPointBijectivityR12
