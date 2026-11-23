import Feit.ModularBlockReductionSupportR2

/-! Full action of an actual central idempotent is detected by the actual
Jordan--Hoelder factors. The reverse implication uses the complementary
idempotent image and Artinian simple submodules with exact multiplicity
additivity. No semisimplicity in positive characteristic is used. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CentralIdempotentSupportR2
open CompositionMultiplicity
universe u
variable {R M T : Type u} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T]

def action (b : R) (hb : IsMulCentral b) : M →ₗ[R] M where
  toFun x := b • x
  map_add' := smul_add b
  map_smul' r x := by
    change b • (r • x) = r • (b • x)
    rw [← mul_smul, ← mul_smul, (hb.comm r).eq]

theorem ker_action_eq_range_complement (b : R) (hb : IsMulCentral b)
    (hi : IsIdempotentElem b) :
    (action (M := M) b hb).ker = (1 - action (M := M) b hb).range := by
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    change x - b • x = x
    change b • x = 0 at hx
    rw [hx, sub_zero]
  · rintro ⟨y, rfl⟩
    change b • (y - b • y) = 0
    rw [smul_sub, ← mul_smul, hi.eq, sub_self]

theorem identity_on_quotient (b : R) (S : Submodule R M)
    (h : ∀ x : M, b • x = x) (x : M ⧸ S) : b • x = x := by
  obtain ⟨y, rfl⟩ := S.mkQ_surjective x
  simpa only [map_smul] using congrArg S.mkQ (h y)

theorem identity_on_factor (b : R) (h : ∀ x : M, b • x = x)
    (s : CompositionSeries (Submodule R M)) (i : Fin s.length)
    (x : compositionFactor s i) : b • x = x :=
  identity_on_quotient b _ (fun y => Subtype.ext (h y.val)) x

variable [IsNoetherian R M] [IsArtinian R M]

theorem identity_of_multiplicity_ne_zero (b : R) (h : ∀ x : M, b • x = x)
    (hn : multiplicity (R := R) T M ≠ 0) : ∀ x : T, b • x = x := by
  classical
  have hex : ∃ i : Fin (chosenSeries (R := R) M).length,
      Nonempty (T ≃ₗ[R] compositionFactor (chosenSeries (R := R) M) i) := by
    by_contra he
    apply hn
    unfold CompositionMultiplicity.multiplicity seriesMultiplicity
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => he ⟨i, hi⟩)
  obtain ⟨i, ⟨e⟩⟩ := hex
  intro x
  apply e.injective
  rw [map_smul]
  exact identity_on_factor b h _ i (e x)

/-- The nonidentity action would produce a simple submodule inside the
complementary image. This argument is valid for arbitrary finite-length modules. -/
theorem identity_of_simple_submodules (b : R) (hb : IsMulCentral b)
    (hi : IsIdempotentElem b)
    (hs : ∀ S : Submodule R M, IsSimpleModule R S → ∀ x : S, b • x = x) :
    ∀ x : M, b • x = x := by
  have hk : (action (M := M) b hb).ker = ⊥ := by
    rcases eq_bot_or_exists_atom_le (action (M := M) b hb).ker with he | ⟨S, hS, hle⟩
    · exact he
    · have hsimple : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
      have hbot : S = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro x hx
        change x = 0
        have hzero : b • x = 0 := hle hx
        have hone : b • x = x := congrArg Subtype.val (hs S hsimple ⟨x, hx⟩)
        exact hone.symm.trans hzero
      exact False.elim (hS.ne_bot hbot)
  have hinj := LinearMap.ker_eq_bot.mp hk
  intro x
  apply hinj
  change b • (b • x) = b • x
  rw [← mul_smul, hi.eq]

end Feit.CentralIdempotentSupportR2

namespace Feit.ModularBlocks
open CompositionMultiplicity SimpleRepresentationClasses CentralIdempotentSupportR2
universe u
variable {K G V : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A genuine block idempotent acts as identity on the entire module exactly
when it acts as identity on every actual nonzero JH constituent. -/
theorem supports_iff_jhSupported (b : Block K G) (ρ : Representation K G V) :
    Supports b ρ ↔ JHSupported b ρ := by
  let : IsNoetherian (MonoidAlgebra K G) ρ.asModule := isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K G) ρ.asModule := isArtinian_of_tower K inferInstance
  constructor
  · intro h c hc
    apply identity_of_multiplicity_ne_zero b.val h
    rwa [compositionWeight_eq_repMultiplicity] at hc
  · intro h
    apply identity_of_simple_submodules b.val b.property.central b.property.idempotent
    intro S hS
    let : IsSimpleModule (MonoidAlgebra K G) S := hS
    obtain ⟨c, ⟨e⟩⟩ := RegularSimpleClasses.exists_carrier_equiv (MonoidAlgebra K G) S
    have hc : compositionWeight ρ c ≠ 0 := by
      have he := multiplicity_submodule_quotient (R := MonoidAlgebra K G) (Carrier K G c) S
      rw [multiplicity_equiv (Carrier K G c) e, CompositionMultiplicity.multiplicity_self] at he
      change multiplicity (R := MonoidAlgebra K G) (Carrier K G c) ρ.asModule ≠ 0
      omega
    let f : S ≃ₗ[MonoidAlgebra K G] (representation K G c).asModule :=
      e.trans (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)).symm
    intro x
    apply f.injective
    rw [map_smul]
    exact h c hc (f x)

end Feit.ModularBlocks
