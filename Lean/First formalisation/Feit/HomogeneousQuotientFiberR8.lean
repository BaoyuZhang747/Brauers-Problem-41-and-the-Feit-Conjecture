import Feit.HomogeneousQuotientDescentR8

/-! The identity fiber of the actual quotient is the specified subgroup.
The proof uses the genuine torsor isomorphism and works for every scheme
mapping to the base. This is not surjectivity of arbitrary quotient points:
the identity fiber already has its specified global identity lift.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientFiberR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
universe u
variable (k : Type u) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}
variable (Q : QuotientData k G H i) (T : Over (Spec (CommRingCat.of k)))

private def liftUnderlying (a b : T ⟶ G.X)
    (h : a ≫ Q.quotientMap = b ≫ Q.quotientMap) : T.left ⟶ (G.X ⨯ H.X).left :=
  pullback.lift a.left b.left (congrArg (fun f => f.left) h) ≫ Q.torsorIso.inv

private theorem liftUnderlying_fst (a b : T ⟶ G.X)
    (h : a ≫ Q.quotientMap = b ≫ Q.quotientMap) :
    liftUnderlying k Q T a b h ≫ (prod.fst : G.X ⨯ H.X ⟶ G.X).left = a.left := by
  rw [← Q.torsor_fst]
  simp only [liftUnderlying, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

private theorem liftUnderlying_mul (a b : T ⟶ G.X)
    (h : a ≫ Q.quotientMap = b ≫ Q.quotientMap) :
    liftUnderlying k Q T a b h ≫ (rightMultiply k G H i).left = b.left := by
  rw [← Q.torsor_snd]
  simp only [liftUnderlying, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]

/-- The torsor isomorphism provides the actual scheme-valued pair (a,h). -/
def torsorPoint (a b : T ⟶ G.X)
    (h : a ≫ Q.quotientMap = b ≫ Q.quotientMap) : T ⟶ G.X ⨯ H.X :=
  Over.homMk (liftUnderlying k Q T a b h) (by
    rw [← Over.w (prod.fst : G.X ⨯ H.X ⟶ G.X), ← Category.assoc,
      liftUnderlying_fst]
    exact a.w)

theorem torsorPoint_fst (a b : T ⟶ G.X)
    (h : a ≫ Q.quotientMap = b ≫ Q.quotientMap) :
    torsorPoint k Q T a b h ≫ prod.fst = a := by
  apply Over.OverMorphism.ext
  exact liftUnderlying_fst k Q T a b h

theorem torsorPoint_mul (a b : T ⟶ G.X)
    (h : a ≫ Q.quotientMap = b ≫ Q.quotientMap) :
    torsorPoint k Q T a b h ≫ rightMultiply k G H i = b := by
  apply Over.OverMorphism.ext
  exact liftUnderlying_mul k Q T a b h

/-- Equality in the quotient has an actual subgroup difference, since both
points in this statement are already given global lifts in G. -/
theorem quotient_eq_iff (a b : T ⟶ G.X) :
    a ≫ Q.quotientMap = b ≫ Q.quotientMap ↔
      ∃ h : T ⟶ H.X, a * (h ≫ i.hom.hom) = b := by
  constructor
  · intro he
    refine ⟨torsorPoint k Q T a b he ≫ prod.snd, ?_⟩
    have hm := torsorPoint_mul k Q T a b he
    simpa only [rightMultiply, MonObj.comp_mul, Category.assoc,
      torsorPoint_fst] using hm
  · rintro ⟨h,rfl⟩
    exact (right_invariant_points k Q T a h).symm

/-- Exact identity-fiber factorization through the original inclusion. -/
theorem identity_fiber_iff (g : T ⟶ G.X) :
    g ≫ Q.quotientMap = (1 : T ⟶ G.X) ≫ Q.quotientMap ↔
      ∃ h : T ⟶ H.X, h ≫ i.hom.hom = g := by
  rw [eq_comm, quotient_eq_iff]
  simp only [one_mul]

/-- The identity pair in two quotients has the literal intersection
factorization condition, on every scheme over the base. -/
theorem identity_pair_fiber_iff
    {J : Grp (Over (Spec (CommRingCat.of k)))} {j : J ⟶ G}
    (R : QuotientData k G J j) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap = (1 : T ⟶ G.X) ≫ Q.quotientMap ∧
     g ≫ R.quotientMap = (1 : T ⟶ G.X) ≫ R.quotientMap) ↔
    (∃ h : T ⟶ H.X, h ≫ i.hom.hom = g) ∧
      (∃ h : T ⟶ J.X, h ≫ j.hom.hom = g) := by
  rw [identity_fiber_iff k Q T, identity_fiber_iff k R T]

end Feit.HomogeneousQuotientFiberR8
