import Feit.SemisimpleMultiplicity

/-!
# Actual finite simple classes from the regular module

Every simple module is a quotient of the regular module, so it occurs in the
actual regular composition series. Quotienting its finite factor indices by
literal module equivalence produces a finite, nonredundant family covering
all simple modules. No class-coverage or semisimplicity premise is used.
-/

noncomputable section
namespace Feit.RegularSimpleClasses

open CompositionMultiplicity

universe u
variable (R : Type u) [Ring R] [IsNoetherian R R] [IsArtinian R R]

abbrev Index := Fin (chosenSeries (R := R) R).length
abbrev Factor (i : Index R) := compositionFactor (chosenSeries (R := R) R) i

instance (i : Index R) : IsSimpleModule R (Factor R i) :=
  compositionFactor_isSimple _ i

variable {R}

/-- Every actual simple module has positive multiplicity in the regular module. -/
theorem multiplicity_regular_pos (M : Type u) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : 0 < multiplicity (R := R) M R := by
  let : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective R hm
  let e : (R ⧸ f.ker) ≃ₗ[R] M := LinearMap.quotKerEquivOfSurjective f hf
  have h := multiplicity_submodule_quotient (R := R) M f.ker
  rw [multiplicity_equiv M e, multiplicity_self] at h
  omega

/-- Coverage is proved by actual quotient maps and the actual composition count. -/
theorem exists_factor_equiv (M : Type u) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : ∃ i : Index R, Nonempty (M ≃ₗ[R] Factor R i) := by
  classical
  by_contra h
  have hz : multiplicity (R := R) M R = 0 := by
    unfold multiplicity seriesMultiplicity
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => h ⟨i, hi⟩)
  have hp := multiplicity_regular_pos (R := R) M
  omega

variable (R)

def factorSetoid : Setoid (Index R) where
  r i j := Nonempty (Factor R i ≃ₗ[R] Factor R j)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl R _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- A finite set of actual simple-module isomorphism classes. -/
def Class := Quotient (factorSetoid R)

instance : Finite (Class R) := inferInstanceAs (Finite (Quotient (factorSetoid R)))
instance : Fintype (Class R) := Fintype.ofFinite _
instance : DecidableEq (Class R) := Classical.decEq _

abbrev representative (c : Class R) : Index R := Quotient.out c
abbrev Carrier (c : Class R) := Factor R (representative R c)

instance (c : Class R) : IsSimpleModule R (Carrier R c) := inferInstance

theorem class_eq_iff (c d : Class R) :
    c = d ↔ Nonempty (Carrier R c ≃ₗ[R] Carrier R d) := by
  constructor
  · rintro rfl
    exact ⟨LinearEquiv.refl R _⟩
  · intro h
    have he : Quotient.mk (factorSetoid R) (representative R c) =
        Quotient.mk (factorSetoid R) (representative R d) := Quotient.sound h
    exact (Quotient.out_eq c).symm.trans (he.trans (Quotient.out_eq d))

/-- The selected representative family covers every simple module. -/
theorem exists_carrier_equiv (M : Type u) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : ∃ c : Class R, Nonempty (M ≃ₗ[R] Carrier R c) := by
  obtain ⟨i, ⟨e⟩⟩ := exists_factor_equiv (R := R) M
  let c : Class R := Quotient.mk (factorSetoid R) i
  have h : Nonempty (Factor R i ≃ₗ[R] Carrier R c) :=
    Quotient.exact (Quotient.out_eq c).symm
  obtain ⟨f⟩ := h
  exact ⟨c, ⟨e.trans f⟩⟩

/-- There is exactly one class for each actual simple module. -/
theorem exists_unique_carrier_equiv (M : Type u) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : ∃! c : Class R, Nonempty (M ≃ₗ[R] Carrier R c) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_carrier_equiv R M
  refine ⟨c, ⟨e⟩, ?_⟩
  intro d hd
  obtain ⟨f⟩ := hd
  exact (class_eq_iff R d c).mpr ⟨f.symm.trans e⟩

end Feit.RegularSimpleClasses
