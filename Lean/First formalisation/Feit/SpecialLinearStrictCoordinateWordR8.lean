import Feit.SpecialLinearStrictCoordinateMapR8
import Feit.SpecialLinearStrictCoordinatePowerR8
import Feit.SpecialLinearStrictWordEquivR8
import Feit.SpecialLinearStrictPolynomialSchemeR8

/-! The literal strict polynomial word has an injective coordinate pullback.
The proof factors it into the actual prime-power coordinate map and the
actual invertible graph/permutation coordinate map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictCoordinateWordR8
open SpecialLinearStrictCoordinateR6 SpecialLinearStrictEntriesR6
open SpecialLinearStrictPolynomialR8 SpecialLinearStrictWordEquivR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p] (w : I → ℤ)

def transformPullback (b : Bool) (e : Equiv.Perm I) :
    KernelRing K I (targetWeight I w b e) →ₐ[K] KernelRing K I w :=
  SpecialLinearStrictCoordinateMapR8.pullback K I w (targetWeight I w b e)
    (fun A _ _=>transform I w b e A)
    (fun A B _ _ _ _ f g=>transform_natural I w b e A B f.toRingHom g)

theorem transformPullback_injective (b : Bool) (e : Equiv.Perm I) :
    Function.Injective (transformPullback K I w b e) :=
  SpecialLinearStrictCoordinateMapR8.pullback_injective K I w (targetWeight I w b e)
    _ _ (equiv I w b e (KernelRing K I (targetWeight I w b e))).surjective

def pullback (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    KernelRing K I (targetWeight I w b e) →ₐ[K] KernelRing K I w :=
  SpecialLinearStrictCoordinateMapR8.pullback K I w (targetWeight I w b e)
    (fun A _ _=>word I K p w r b e A)
    (fun A B _ _ _ _ f g=>word_natural I K p w r b e A B f g)

theorem pullback_factor (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    pullback K I p w r b e=
      (SpecialLinearStrictCoordinatePowerR8.pullback K I p w r).comp
        (transformPullback K I w b e) := by
  apply (coordinateEquiv K I (targetWeight I w b e)).injective
  change toKernel K I (targetWeight I w b e) _=toKernel K I (targetWeight I w b e) _
  have hw := SpecialLinearStrictCoordinateMapR8.pullback_points K I w
    (targetWeight I w b e)
    (fun A _ _=>word I K p w r b e A)
    (fun A B _ _ _ _ f g=>word_natural I K p w r b e A B f g)
    (KernelRing K I w) (AlgHom.id K _)
  rw [AlgHom.id_comp] at hw
  unfold pullback transformPullback
  rw [hw]
  have ht := SpecialLinearStrictCoordinateMapR8.pullback_points K I w
    (targetWeight I w b e)
    (fun A _ _=>transform I w b e A)
    (fun A B _ _ _ _ f g=>transform_natural I w b e A B f.toRingHom g)
    (KernelRing K I w) (SpecialLinearStrictCoordinatePowerR8.pullback K I p w r)
  rw [ht,SpecialLinearStrictCoordinatePowerR8.pullback,toKernel_fromKernel]
  rfl

theorem pullback_injective (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    Function.Injective (pullback K I p w r b e) := by
  rw [pullback_factor]
  exact (SpecialLinearStrictCoordinatePowerR8.pullback_injective K I p w r).comp
    (transformPullback_injective K I w b e)

theorem word_underlying (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    (SpecialLinearStrictPolynomialSchemeR8.word K I p w r b e).hom.hom.left=
      Spec.map (CommRingCat.ofHom (pullback K I p w r b e).toRingHom) := rfl

end Feit.SpecialLinearStrictCoordinateWordR8
