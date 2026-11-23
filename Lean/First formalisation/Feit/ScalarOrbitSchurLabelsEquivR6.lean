import Feit.ScalarOrbitSchurLabelsR6

/-! At a stable finite variable bound, the full weighted Schur indices
parametrize every bounded scalar label, not merely an injected subfamily. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarOrbitSchurLabelsEquivR6
open FinitePointPartitionLabelsR6 BoundedPermutationOrbitsR3
open MarkedSquareOrbitVectorsR6 ScalarOrbitSchurLabelsR6

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

theorem points_rank (N : ℕ) (lam : Labels f N) :
    rank f (points f lam) (points_invariant f lam)=N := by
  unfold rank
  rw [descend_weighted_sum,points_sum]

theorem ofIndex_surjective (n N : ℕ) (hn : N≤n) : Function.Surjective (ofIndex f n N) := by
  intro lam
  have hr := points_rank f N lam
  let j := targetIndex f (points f lam) (points_invariant f lam) n (hr.trans_le hn)
  have hh : ofIndex f n (rank f (points f lam) (points_invariant f lam)) j =
      hr.symm ▸ lam := by
    apply Subtype.ext
    funext o
    rw [ofIndex_target]
    have cast_apply (a b : ℕ) (he : a=b) (la : Labels f a) (o : BoundedOrbits f b) :
        (he ▸ la).val o=extend f la o.val := by
      subst b
      exact (extend_apply f la o).symm
    rw [cast_apply]
    induction o.val using Quotient.inductionOn with
    | h x => rfl
  refine ⟨hr ▸ j,?_⟩
  have cast_ofIndex (a b : ℕ) (he : a=b)
      (idx : MultialphabetSchurBasisR6.Index (orbitDegree f) n a) :
      ofIndex f n b (he ▸ idx)=he ▸ ofIndex f n a idx := by
    subst b
    rfl
  rw [cast_ofIndex,hh]
  have cast_cancel (a b : ℕ) (he : a=b) (la : Labels f b) :
      he ▸ (he.symm ▸ la)=la := by
    subst b
    rfl
  exact cast_cancel _ _ hr lam

def equiv (n N : ℕ) (hn : N≤n) :
    MultialphabetSchurBasisR6.Index (orbitDegree f) n N ≃ Labels f N :=
  Equiv.ofBijective (ofIndex f n N) ⟨ofIndex_injective f n N,ofIndex_surjective f n N hn⟩

end Feit.ScalarOrbitSchurLabelsEquivR6
