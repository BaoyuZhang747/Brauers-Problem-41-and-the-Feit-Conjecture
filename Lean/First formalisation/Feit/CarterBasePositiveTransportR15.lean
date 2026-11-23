import Feit.CarterTransportedBaseR15
import Feit.CarterGalleryRootCertificatesR14

/-! Constructive positive-root transport to an arbitrary actual base.
A simple reflection removes one disagreement at a minimum; positive-root
additive induction and actual root negation then give both directions.
No chamber transitivity or arbitrary-base Coxeter realization is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterBasePositiveTransportR15
open CarterSplitRootCarrierR14 CarterTransportedBaseR15
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def disagreements (target : P.Base) (w : D.W) : Finset I :=
  Finset.univ.filter fun a => b.IsPos a ∧
    ¬ target.IsPos (rootAction P C.rootWeyl w a)

theorem mem_disagreements (target : P.Base) (w : D.W) (a : I) :
    a ∈ disagreements C target w ↔
      b.IsPos a ∧ ¬ target.IsPos (rootAction P C.rootWeyl w a) := by
  simp only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Right reflection at a disagreeing simple root erases exactly that root,
after reindexing the remaining roots by the actual reflection permutation. -/
theorem disagreement_card_reflection (target : P.Base) (w : D.W)
    (a : I) (ha : a ∈ b.support)
    (hneg : ¬ target.IsPos (rootAction P C.rootWeyl w a)) :
    (disagreements C target (w * rootReflection P C.rootWeyl a)).card =
      ((disagreements C target w).erase a).card := by
  have hself : target.IsPos
      (rootAction P C.rootWeyl (w * rootReflection P C.rootWeyl a) a) := by
    rw [rootAction_reflection_self]
    exact (reflected_self_pos_iff P target _).mpr hneg
  refine Finset.card_bij (fun x _ => P.reflectionPerm a x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxpos, hxneg⟩ := (mem_disagreements C target _ x).mp hx
    have hxa : x ≠ a := by
      intro h
      subst x
      exact hxneg hself
    have hrne : P.reflectionPerm a x ≠ a := by
      intro heq
      have hback : x = P.reflectionPerm a a := by
        simpa only [P.reflectionPerm_self] using congrArg (P.reflectionPerm a) heq
      have hbad : b.IsPos (P.reflectionPerm a a) := hback ▸ hxpos
      exact ((reflected_self_pos_iff P b a).mp hbad) (b.isPos_of_mem_support ha)
    refine Finset.mem_erase.mpr ⟨hrne, (mem_disagreements C target _ _).mpr ?_⟩
    refine ⟨hxpos.reflectionPerm ha hxa, ?_⟩
    simpa only [map_mul, Equiv.Perm.mul_apply, rootAction_reflection] using hxneg
  · intro x hx y hy hxy
    exact (P.reflectionPerm a).injective hxy
  · intro y hy
    obtain ⟨hya, hymem⟩ := Finset.mem_erase.mp hy
    obtain ⟨hypos, hyneg⟩ := (mem_disagreements C target w y).mp hymem
    refine ⟨P.reflectionPerm a y, (mem_disagreements C target _ _).mpr ?_,
      P.reflectionPerm_self a y⟩
    refine ⟨hypos.reflectionPerm ha hya, ?_⟩
    simpa only [map_mul, Equiv.Perm.mul_apply, rootAction_reflection,
      P.reflectionPerm_self] using hyneg

theorem disagreement_card_lt (target : P.Base) (w : D.W)
    (a : I) (ha : a ∈ b.support)
    (hneg : ¬ target.IsPos (rootAction P C.rootWeyl w a)) :
    (disagreements C target (w * rootReflection P C.rootWeyl a)).card <
      (disagreements C target w).card := by
  rw [disagreement_card_reflection C target w a ha hneg]
  exact Finset.card_erase_lt_of_mem ((mem_disagreements C target w a).mpr
    ⟨b.isPos_of_mem_support ha, hneg⟩)

theorem positive_of_simple_images (target : P.Base) (w : D.W)
    (hsimple : ∀ a ∈ b.support, target.IsPos (rootAction P C.rootWeyl w a))
    (a : I) (ha : b.IsPos a) : target.IsPos (rootAction P C.rootWeyl w a) := by
  apply ha.induction_on_add
  · exact hsimple
  · intro i j k heq hi hj
    apply hi.add (hsimple j hj)
    have h := congrArg (RootPairing.Equiv.weightEquiv P P (C.rootWeyl w).val) heq
    simpa only [map_add, weight_root, rootAction, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, RootPairing.weylGroupToPerm,
      MonoidHom.domRestrict_apply, RootPairing.Equiv.indexHom_apply] using h

theorem isPos_iff_of_simple_images (target : P.Base) (w : D.W)
    (hsimple : ∀ a ∈ b.support, target.IsPos (rootAction P C.rootWeyl w a))
    (a : I) : target.IsPos (rootAction P C.rootWeyl w a) ↔ b.IsPos a := by
  constructor
  · intro htarget
    by_contra hsource
    have hpositive := positive_of_simple_images C target w hsimple
      (P.reflectionPerm a a) ((reflected_self_pos_iff P b a).mpr hsource)
    rw [rootAction_reflected_self] at hpositive
    exact ((reflected_self_pos_iff P target _).mp hpositive) htarget
  · exact positive_of_simple_images C target w hsimple a

/-- The minimum is taken in the natural-number range of the actual finite
root count; no finite enumeration of Weyl elements is required. -/
theorem exists_positive_transport (target : P.Base) :
    ∃ w : D.W, ∀ a : I, target.IsPos (C.act w a) ↔ b.IsPos a := by
  have hex : ∃ n : ℕ, ∃ w : D.W, (disagreements C target w).card = n :=
    ⟨(disagreements C target 1).card, 1, rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  have hmin (v : D.W) :
      (disagreements C target w).card ≤ (disagreements C target v).card := by
    rw [hw]
    exact Nat.find_min' hex ⟨v, rfl⟩
  have hsimple (a : I) (ha : a ∈ b.support) :
      target.IsPos (rootAction P C.rootWeyl w a) := by
    by_contra hneg
    exact (not_lt_of_ge (hmin (w * rootReflection P C.rootWeyl a)))
      (disagreement_card_lt C target w a ha hneg)
  refine ⟨w, ?_⟩
  intro a
  exact isPos_iff_of_simple_images C target w hsimple a

end Feit.CarterBasePositiveTransportR15
