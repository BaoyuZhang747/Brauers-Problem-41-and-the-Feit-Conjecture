import Feit.HigherBSingletonNormalQuotientR56
import Feit.TwoElementLinearCharacters
import Feit.LinearCharacters

/-! Construct the unique nontrivial line on the SAME actual SO/Omega
quotient. Its inflation has exactly Omega as kernel; on the existing GL3
block it detects the determinant square class. No epsilon, nontriviality,
kernel or block-value conclusion is supplied. The published dual-central
twist dictionary identifying this line with the central negative parameter,
and the original Spin/character/series population, remain separate. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups
namespace Feit.HigherBSingletonQuotientLineR56
open Matrix HigherBSingletonSplitOrthogonalR55
open HigherBSingletonOrthogonalFieldModelR55 HigherBSingletonOriginalOmegaR55
open HigherBSingletonNormalSpinorR55 HigherBSingletonNormalQuotientR56

private theorem injective_of_two
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = 2)
    (ell : G →* ℂˣ) (hne : ell ≠ 1) : Function.Injective ell := by
  letI : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨mu, hmu⟩ := exists_faithful_linearCharacter (G := G)
  obtain ⟨x, hx, _⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
  have hm : mu ≠ 1 := by
    intro he
    apply hx
    apply hmu
    rw [he]
    rfl
  have he : ell = mu := TwoElementLinearCharacters.eq_of_trivial_iff hG ell mu
    ⟨fun he => False.elim (hne he), fun he => False.elim (hm he)⟩
  rw [he]
  exact hmu

variable (k : Type) [Field k] [Finite k] (n : ℕ)
  (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]

local instance omegaNormal : (omega k n F).Normal := omega_normal k n F

variable (spin : orthogonal k n →* OddOrthogonalSpinorTorusR34.SquareClasses k)
  (hreflection : ∀ a, spin (HigherBSingletonThirdPlaneR55.reflection k n a) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
  (hSL3 : Group.IsPerfect (SL(3,k)))
  (hodd : (2 : k) ≠ 0) (hTaylor : TaylorKernelStatement k n spin)

include hreflection hSL3 hodd hTaylor in
/-- Existence and uniqueness on the actual quotient follow from its derived
cardinality two and the retained two-element character theorem. -/
theorem exists_unique_quotient_line :
    ∃! epsilon : normal k n F ⧸ (omega k n F).subgroupOf (normal k n F) →* ℂˣ,
      epsilon ≠ 1 := by
  have hc := normal_omega_index_two k n F spin hreflection hSL3 hodd hTaylor
  exact (Nat.card_eq_two_iff' (1 :
    normal k n F ⧸ (omega k n F).subgroupOf (normal k n F) →* ℂˣ)).mp
      (TwoElementLinearCharacters.card_characters hc)

/-- The unique line, selected once on the literal quotient. -/
def quotientLine :
    normal k n F ⧸ (omega k n F).subgroupOf (normal k n F) →* ℂˣ :=
  Classical.choose (exists_unique_quotient_line k n F spin hreflection hSL3 hodd hTaylor)

theorem quotientLine_ne_one :
    quotientLine k n F spin hreflection hSL3 hodd hTaylor ≠ 1 :=
  (Classical.choose_spec
    (exists_unique_quotient_line k n F spin hreflection hSL3 hodd hTaylor)).1

theorem quotientLine_unique
    (epsilon : normal k n F ⧸ (omega k n F).subgroupOf (normal k n F) →* ℂˣ)
    (hne : epsilon ≠ 1) :
    epsilon = quotientLine k n F spin hreflection hSL3 hodd hTaylor :=
  (Classical.choose_spec
    (exists_unique_quotient_line k n F spin hreflection hSL3 hodd hTaylor)).2 epsilon hne

theorem quotientLine_injective :
    Function.Injective (quotientLine k n F spin hreflection hSL3 hodd hTaylor) :=
  injective_of_two (normal_omega_index_two k n F spin hreflection hSL3 hodd hTaylor)
    _ (quotientLine_ne_one k n F spin hreflection hSL3 hodd hTaylor)

/-- Inflation is along the original normal/Omega quotient map. -/
def inflatedLine : normal k n F →* ℂˣ :=
  (quotientLine k n F spin hreflection hSL3 hodd hTaylor).comp
    (QuotientGroup.mk' ((omega k n F).subgroupOf (normal k n F)))

theorem inflatedLine_kernel :
    (inflatedLine k n F spin hreflection hSL3 hodd hTaylor).ker =
      (omega k n F).subgroupOf (normal k n F) := by
  rw [inflatedLine, MonoidHom.ker_comp_of_injective _ _
    (quotientLine_injective k n F spin hreflection hSL3 hodd hTaylor)]
  exact QuotientGroup.ker_mk' _

/-- On the actual disjoint-support GL3 block, the constructed line detects
precisely whether the determinant is a square. -/
theorem normalBlock_value_eq_one_iff (g : GL (Fin 3) k) :
    inflatedLine k n F spin hreflection hSL3 hodd hTaylor (normalBlock k n F g) = 1 ↔
      GeneralLinearGroup.det g ∈ (powMonoidHom (α := kˣ) 2).range := by
  change normalBlock k n F g ∈
    (inflatedLine k n F spin hreflection hSL3 hodd hTaylor).ker ↔ _
  rw [inflatedLine_kernel, ← spinor_kernel k n F spin hodd hTaylor]
  change spinor k n F spin
    ⟨iota k n F (g, 1), iota_mem_normal k n F _⟩ = 1 ↔ _
  rw [spinor_iota k n F spin hreflection hSL3]
  exact QuotientGroup.eq_one_iff _

end Feit.HigherBSingletonQuotientLineR56
