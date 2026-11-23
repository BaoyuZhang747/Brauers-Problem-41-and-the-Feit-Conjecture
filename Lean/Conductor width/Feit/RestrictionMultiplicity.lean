import Feit.CompositionMultiplicityExact
import Mathlib.Algebra.BigOperators.Fin

/-!
# Restriction of actual composition multiplicities

A composition series over a larger ring is a filtration over the smaller
ring. Actual exact-sequence additivity gives the sum of the smaller-ring
multiplicities of its factors. The reduced module need not be semisimple.
-/

noncomputable section
namespace Feit.CompositionMultiplicity

private theorem sum_of_steps (n : ℕ) (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ)
    (h : ∀ i, a i.succ = a i.castSucc + b i) :
    a (Fin.last n) = a 0 + ∑ i, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    change a (Fin.last n).succ = _
    rw [h (Fin.last n), Fin.sum_univ_castSucc]
    have hi := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun i => h i.castSucc)
    simpa only [Fin.castSucc_zero, add_assoc] using congrArg (· + b (Fin.last n)) hi

universe u
variable {R S M : Type u} [Ring R] [Ring S] [SMul S R]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [IsNoetherian S M] [IsArtinian S M]

instance restrictedSubmoduleNoetherian (L : Submodule R M) : IsNoetherian S L :=
  isNoetherian_of_injective (L.subtype.restrictScalars S) L.injective_subtype

instance restrictedSubmoduleArtinian (L : Submodule R M) : IsArtinian S L :=
  isArtinian_of_injective (L.subtype.restrictScalars S) L.injective_subtype

instance restrictedFactorArtinian (L : Submodule R M) (J : Submodule R L) :
    IsArtinian S (L ⧸ J) :=
  isArtinian_of_surjective L (J.mkQ.restrictScalars S) J.mkQ_surjective

variable (T : Type u) [AddCommGroup T] [Module S T]

theorem multiplicity_restrict_step (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) :
    multiplicity (R := S) T (s i.succ) =
      multiplicity (R := S) T (s i.castSucc) +
        multiplicity (R := S) T (compositionFactor s i) := by
  let f : s i.castSucc →ₗ[S] s i.succ :=
    (Submodule.inclusion (s.step i).le).restrictScalars S
  let J : Submodule R (s i.succ) := (s i.castSucc).comap (s i.succ).subtype
  let g : s i.succ →ₗ[S] compositionFactor s i := J.mkQ.restrictScalars S
  have hf : Function.Injective f := Submodule.inclusion_injective (s.step i).le
  have hg : Function.Surjective g := J.mkQ_surjective
  have he : Function.Exact f g := by
    change Function.Exact (Submodule.inclusion (s.step i).le) J.mkQ
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]
  exact multiplicity_exact (R := S) T f g hf hg he

/-- Literal restriction coefficient identity, obtained from actual factors
and exact sequences, before grouping equal larger-ring simple factors. -/
theorem multiplicity_restrict_eq_sum (s : CompositionSeries (Submodule R M))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤) :
    multiplicity (R := S) T M =
      ∑ i : Fin s.length, multiplicity (R := S) T (compositionFactor s i) := by
  have h := sum_of_steps s.length (fun i => multiplicity (R := S) T (s i))
    (fun i => multiplicity (R := S) T (compositionFactor s i))
    (multiplicity_restrict_step T s)
  change multiplicity (R := S) T s.last = multiplicity (R := S) T s.head + _ at h
  rw [hhead, hlast, multiplicity_subsingleton (R := S) T (M := (⊥ : Submodule R M)),
    zero_add] at h
  exact (multiplicity_equiv T (Submodule.topEquiv.restrictScalars S)).symm.trans h

end Feit.CompositionMultiplicity
