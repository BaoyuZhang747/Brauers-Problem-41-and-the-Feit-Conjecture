import Feit.F42FaithfulOriginalPopulationR55
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Exact source102 application at the designated ATLAS cover N=2.F4(2),
printed overgroup E, embedding and faithful rows96..170. Objects contains
only the named maps/elements/characters; RawInput is the cited assertion on
those SAME objects, with no arbitrary inhabitant or new axiom. The quotient
pi is literally mk':N->N/Z(N). Ordinary extensions are not models over their
character fields. Rows167/168 keep their original Q(sqrt2) fields.

Center bookkeeping and the application to the prescribed faithful rho are
native. Actual ATLAS interpretation, the separate period/Brauer sources and
the nonfaithful quotient application retain their precise boundaries. -/
noncomputable section
set_option Elab.async false
namespace Feit.F42OriginalAtlasInputR57
open F42FaithfulTableFieldsR55

variable {N E : Type} [Group N] [Group E]

/-- Normality is derived for the literal image of the same center. -/
theorem center_image_normal (j : N →* E) (hj : Function.Injective j)
    (hn : j.range.Normal) : ((Subgroup.center N).map j).Normal := by
  letI : j.range.Normal := hn
  let e : N ≃* j.range := MonoidHom.ofInjective hj
  refine ⟨?_⟩
  intro x hx y
  obtain ⟨z, hz, rfl⟩ := hx
  let a : MulAut N := (e.trans (MulAut.conjNormal y)).trans e.symm
  refine ⟨a z, (Subgroup.centerCongr a ⟨z,hz⟩).property, ?_⟩
  change ((e (a z) : j.range) : E) = y * j z * y⁻¹
  exact congrArg Subtype.val (e.apply_symm_apply ((MulAut.conjNormal y) (e z)))

/-- A generator and its order follow from the cited two-element center. -/
theorem exists_center_generator [Finite N]
    (hcard : Nat.card (Subgroup.center N) = 2) :
    ∃ z : Subgroup.center N,
      (∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z) ∧ orderOf z = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have htwo : 1 < Nat.card (Subgroup.center N) := by rw [hcard]; decide
  letI : Nontrivial (Subgroup.center N) := Finite.one_lt_card_iff_nontrivial.mp htwo
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center N)
  have hsp : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z :=
    fun _ => mem_zpowers_of_prime_card hcard hz
  exact ⟨z,hsp,(orderOf_eq_card_of_forall_mem_zpowers hsp).trans hcard⟩

/-- The named original objects, fixed before any source assertion. -/
structure Objects (N E : Type) [Group N] [Group E] where
  j : N →* E
  t : E
  gamma : MulAut N
  gammaQ : MulAut (N ⧸ Subgroup.center N)
  U : Subgroup (N ⧸ Subgroup.center N)
  u8 : U
  u13 : U
  u16 : U
  u17 : N ⧸ Subgroup.center N
  h24 : E
  h40 : E
  row : Fin 75 → OrdinaryIrreducibleCharacter N

/-- Precise structural/element/table clauses of the existing ATLAS input,
asserted only at its designated original Objects in the source application.
No Geometry, TableData, full stabilizer or matched result is a source field. -/
structure RawInput (O : Objects N E) : Prop where
  injective : Function.Injective O.j
  normal : O.j.range.Normal
  index : letI := normal; Nat.card (E ⧸ O.j.range) = 2
  t_square : O.t ^ 2 = 1
  t_outside : O.t ∉ O.j.range
  covariance : ∀ g, O.j (O.gamma g) = O.t * O.j g * O.t⁻¹
  center_order : Nat.card (Subgroup.center N) = 2
  quotient_outer_index : (innerAutomorphisms (N ⧸ Subgroup.center N)).index = 2
  quotient_covariance : ∀ g, O.gammaQ (QuotientGroup.mk' (Subgroup.center N) g) =
    QuotientGroup.mk' (Subgroup.center N) (O.gamma g)
  quotient_noninner : O.gammaQ ∉ innerAutomorphisms (N ⧸ Subgroup.center N)
  U_perfect : Group.IsPerfect O.U
  U_multiplier : FixedCoverDerivedR36.TrivialMultiplierInput O.U
  U_fixed : ∀ u : O.U, O.gammaQ u = u
  u8_order : orderOf O.u8 = 8
  u13_order : orderOf O.u13 = 13
  u16_order : orderOf O.u16 = 16
  u17_order : orderOf O.u17 = 17
  h24_order : orderOf O.h24 = 24
  h24_quotient_order : letI := center_image_normal O.j injective normal;
    orderOf (QuotientGroup.mk' ((Subgroup.center N).map O.j) O.h24) = 24
  h24_outside : O.h24 ∉ O.j.range
  h40_order : orderOf O.h40 = 40
  h40_quotient_order : letI := center_image_normal O.j injective normal;
    orderOf (QuotientGroup.mk' ((Subgroup.center N).map O.j) O.h40) = 40
  h40_outside : O.h40 ∉ O.j.range
  faithful : ∀ i, Function.Injective (O.row i).representation
  exhaustive : ∀ rho : OrdinaryIrreducibleCharacter N,
    Function.Injective rho.representation → ∃ i, ∀ g, (O.row i).character g = rho.character g
  field : ∀ i, (O.row i).field = originalField (rowKind i)
  moved : ∀ i, (rowKind i).moved = true →
    ∃ g, (O.row i).character (O.gamma g) ≠ (O.row i).character g
  fixed : ∀ i, (rowKind i).moved = false →
    ∀ g, (O.row i).character (O.gamma g) = (O.row i).character g
  extension : ∀ i, (rowKind i).moved = false →
    ∃ X : OrdinaryIrreducibleCharacter E,
      (∀ g, X.character (O.j g) = (O.row i).character g) ∧
      X.field = extensionField (rowKind i)

/-- The actual quotient covariance identifies the existing native descent. -/
theorem quotient_action (O : Objects N E) (H : RawInput O) :
    CenterQuotientAutomorphisms.automorphismHom
      (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
      (QuotientGroup.ker_mk' _) O.gamma = O.gammaQ := by
  ext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center N) q
  exact (CenterQuotientAutomorphisms.automorphismHom_projection
    (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _) O.gamma g).trans (H.quotient_covariance g).symm

/-- Populate the existing geometry, choosing the center generator once. -/
def geometry [Finite N] (O : Objects N E) (H : RawInput O) :
    F42FaithfulOriginalPopulationR55.Geometry N E := by
  let hz := exists_center_generator H.center_order
  let z := Classical.choose hz
  have hspec := Classical.choose_spec hz
  exact {
    j := O.j
    injective := H.injective
    normal := H.normal
    index := H.index
    t := O.t
    t_square := H.t_square
    t_outside := H.t_outside
    gamma := O.gamma
    covariance := H.covariance
    center_order := H.center_order
    quotient_outer_index := H.quotient_outer_index
    quotient_noninner := by rw [quotient_action O H]; exact H.quotient_noninner
    z := z
    z_spans := hspec.1
    z_order := hspec.2
    U := O.U
    U_perfect := H.U_perfect
    U_multiplier := H.U_multiplier
    U_fixed := fun g hg => (H.quotient_covariance g).symm.trans (H.U_fixed ⟨_,hg⟩)
    u8 := O.u8
    u8_order := H.u8_order
    u13 := O.u13
    u13_order := H.u13_order
    u16 := O.u16
    u16_order := H.u16_order
    u17 := O.u17
    u17_order := H.u17_order
    center_image_normal := center_image_normal O.j H.injective H.normal
    h24 := O.h24
    h24_order := H.h24_order
    h24_quotient_order := H.h24_quotient_order
    h24_outside := H.h24_outside
    h40 := O.h40
    h40_order := H.h40_order
    h40_quotient_order := H.h40_quotient_order
    h40_outside := H.h40_outside }

/-- Literal faithful rows and ordinary extensions on that same geometry. -/
def tableData [Finite N] (O : Objects N E) (H : RawInput O) :
    F42FaithfulOriginalPopulationR55.TableData (geometry O H) where
  row := O.row
  faithful := H.faithful
  exhaustive := H.exhaustive
  field := H.field
  moved := H.moved
  fixed := H.fixed
  extension := H.extension

/-- Existing five-branch construction at the SAME prescribed faithful rho. -/
theorem original_faithful [Finite N] [Nontrivial N] [Group.IsPerfect N] [Finite E]
    (O : Objects N E) (H : RawInput O) (periods : PeriodInputs)
    (hB : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (rho : OrdinaryIrreducibleCharacter N) (hf : Function.Injective rho.representation) :
    Nonempty (CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer) :=
  F42FaithfulOriginalPopulationR55.original_faithful_relation
    (geometry O H) (tableData O H) periods hB rho hf

end Feit.F42OriginalAtlasInputR57
