import Feit.ConductorWidthFieldsLocal
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Finite complex duals and the actual bad-character subgroups

The annihilator of each nontrivial local group is a proper subgroup of the
finite complex character group. Separation and extension use Mathlib's proved
finite abelian duality, with the required roots supplied by `ℂ`.
-/

noncomputable section
namespace Feit.ConductorWidth

section Dual
variable {A : Type*} [Group A]

def annihilator (H : Subgroup A) : Subgroup (A →* ℂˣ) where
  carrier := {η | ∀ g ∈ H, η g = 1}
  one_mem' := by intro g hg; rfl
  mul_mem' := by
    intro η θ hη hθ g hg
    change η g * θ g = 1
    rw [hη g hg, hθ g hg, one_mul]
  inv_mem' := by
    intro η hη g hg
    change (η g)⁻¹ = 1
    rw [hη g hg, inv_one]

@[simp]
theorem mem_annihilator (H : Subgroup A) (η : A →* ℂˣ) :
    η ∈ annihilator H ↔ ∀ g ∈ H, η g = 1 := Iff.rfl

theorem not_mem_annihilator (H : Subgroup A) (η : A →* ℂˣ) :
    η ∉ annihilator H ↔ ∃ g ∈ H, η g ≠ 1 := by
  simp only [mem_annihilator, not_forall, exists_prop]

theorem complexDual_finite [Finite A] : Finite (A →* ℂˣ) := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  infer_instance

end Dual

section CommutativeDual
variable {A : Type*} [CommGroup A] [Finite A]

theorem complexDual_separates {a : A} (ha : a ≠ 1) :
    ∃ η : A →* ℂˣ, η a ≠ 1 := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha

def complexDualEquiv : (A →* ℂˣ) ≃* A := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some

theorem complexDual_card : Nat.card (A →* ℂˣ) = Nat.card A :=
  Nat.card_congr (complexDualEquiv (A := A)).toEquiv

theorem annihilator_ne_top {H : Subgroup A} (hH : H ≠ ⊥) :
    annihilator H ≠ ⊤ := by
  intro htop
  have hbot : H ≤ ⊥ := by
    intro a ha
    change a = 1
    by_contra h
    obtain ⟨η, hη⟩ := complexDual_separates h
    have hm : η ∈ annihilator H := by rw [htop]; exact Subgroup.mem_top η
    exact hη ((mem_annihilator H η).1 hm a ha)
  exact hH (le_antisymm hbot bot_le)

theorem complexDual_extension (H : Subgroup A) (η : H →* ℂˣ) :
    ∃ θ : A →* ℂˣ, θ.comp H.subtype = η := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact MonoidHom.domRestrict_surjective (M := ℂ) H η

theorem annihilator_eq_restriction_kernel (H : Subgroup A) :
    annihilator H = (MonoidHom.domRestrictHom H ℂˣ).ker := by
  ext η
  constructor
  · intro h
    change MonoidHom.domRestrictHom H ℂˣ η = 1
    apply MonoidHom.ext
    intro g
    exact h g g.property
  · intro h g hg
    change MonoidHom.domRestrictHom H ℂˣ η = 1 at h
    exact DFunLike.congr_fun h ⟨g, hg⟩

/-- The exact prime-index fact used by primary averaging in the threshold
argument; in general the annihilator index is the order of its subgroup. -/
theorem annihilator_index (H : Subgroup A) :
    (annihilator H).index = Nat.card H := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  rw [annihilator_eq_restriction_kernel, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (MonoidHom.domRestrict_surjective (M := ℂ) H),
    Subgroup.card_top, complexDual_card]

end CommutativeDual

def localAnnihilator (F : IntermediateField ℚ ℂ) (p : ℕ) :
    Subgroup ((F ≃ₐ[ℚ] F) →* ℂˣ) :=
  annihilator (localGroup F p)

open scoped IsMulCommutative in
theorem localAnnihilator_ne_top {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) {p : ℕ} (hp : p.Prime)
    (hpc : p ∣ conductor F) : localAnnihilator F p ≠ ⊤ := by
  letI := field_finiteDimensional hF
  letI := field_isAbelianGalois hF
  exact annihilator_ne_top (localGroup_ne_bot hF hp hpc)

/-- The exact bridge from the Fourier stabilizer lemma to the conductor
covering argument: a detecting character forces its supplied trace to detect. -/
theorem value_full_prime_power_of_stabilizer_le_kernel
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F) (x : F)
    (η : (F ≃ₐ[ℚ] F) →* ℂˣ) (hfix : ∀ σ, σ x = x → η σ = 1)
    {p : ℕ} (hp : p.Prime) (hpc : p ∣ conductor F)
    (hη : η ∉ localAnnihilator F p) :
    p ^ (conductor F).factorization p ∣
      conductor (IntermediateField.adjoin ℚ {(x : ℂ)}) := by
  obtain ⟨σ, hσ, hne⟩ := (not_mem_annihilator (localGroup F p) η).1 hη
  exact (value_full_prime_power_iff_moved hF x hp hpc).2
    ⟨σ, hσ, fun h => hne (hfix σ h)⟩

end Feit.ConductorWidth
