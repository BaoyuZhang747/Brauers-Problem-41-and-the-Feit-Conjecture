import Feit.CompositionMultiplicity

/-! Canonical composition multiplicity and actual exact-sequence additivity.
No semisimplicity or character compatibility is assumed. -/

noncomputable section
namespace Feit.CompositionMultiplicity

universe u
variable {R : Type u} [Ring R]
variable (T M : Type u) [AddCommGroup T] [Module R T]
  [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]

def chosenSeries : CompositionSeries (Submodule R M) :=
  (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose

theorem chosenSeries_head : (chosenSeries (R := R) M).head = ⊥ :=
  (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec.1

theorem chosenSeries_last : (chosenSeries (R := R) M).last = ⊤ :=
  (exists_compositionSeries_of_isNoetherian_isArtinian R M).choose_spec.2

/-- Number of actual simple composition factors isomorphic to `T`. -/
def multiplicity : ℕ := seriesMultiplicity T (chosenSeries (R := R) M)

theorem multiplicity_eq_series (s : CompositionSeries (Submodule R M))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤) :
    multiplicity (R := R) T M = seriesMultiplicity T s :=
  seriesMultiplicity_eq T _ _ ((chosenSeries_head M).trans hhead.symm)
    ((chosenSeries_last M).trans hlast.symm)

variable {M}

theorem multiplicity_equiv {X : Type u} [AddCommGroup X] [Module R X]
    [IsNoetherian R X] [IsArtinian R X] (e : M ≃ₗ[R] X) :
    multiplicity (R := R) T M = multiplicity (R := R) T X :=
  seriesMultiplicity_eq_of_linearEquiv T e _ _
    (chosenSeries_head M) (chosenSeries_last M)
    (chosenSeries_head X) (chosenSeries_last X)

theorem multiplicity_exact {X Y : Type u}
    [AddCommGroup X] [Module R X] [IsNoetherian R X] [IsArtinian R X]
    [AddCommGroup Y] [Module R Y] [IsNoetherian R Y] [IsArtinian R Y]
    (f : X →ₗ[R] M) (g : M →ₗ[R] Y)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : Function.Exact f g) :
    multiplicity (R := R) T M = multiplicity (R := R) T X +
      multiplicity (R := R) T Y :=
  seriesMultiplicity_eq_add_of_exact T f g hf hg hexact _ _ _
    (chosenSeries_head M) (chosenSeries_last M)
    (chosenSeries_head X) (chosenSeries_last X)
    (chosenSeries_head Y) (chosenSeries_last Y)

theorem multiplicity_submodule_quotient (S : Submodule R M) :
    multiplicity (R := R) T M = multiplicity (R := R) T S +
      multiplicity (R := R) T (M ⧸ S) :=
  multiplicity_exact T S.subtype S.mkQ S.injective_subtype S.mkQ_surjective
    (LinearMap.exact_iff.mpr (by simp))

theorem multiplicity_subsingleton [Subsingleton M] :
    multiplicity (R := R) T M = 0 := by
  let s : CompositionSeries (Submodule R M) := RelSeries.singleton _ ⊥
  rw [multiplicity_eq_series T M s rfl (by exact Subsingleton.elim _ _)]
  apply Finset.sum_eq_zero
  intro i _
  exact Fin.elim0 i

end Feit.CompositionMultiplicity
