import Feit.InductionConstituents
import Feit.ExternalTensor
import Feit.PartitionJordanStringsR3

/-! The GIVEN character is labelled by the actual canonical Jordan map,
the SAME central-cover unipotent bijection, the actual product chart and
the type-A partition maps. The family is their inverse; it is not an input.
The canonical HC coefficient identity and the factor principal-series
source produce a nonzero map into the SAME original coinduced module.

Source applicability fixes the original rational order-five parameter,
connected A4+A4 centralizer, selected qSC/tauSC and positive even f. In the
split branch A is the actual SL5 over the original field, B its actual
Borel, E the actual rational series, and UH/UC/UA the actual unipotent
subsets. J is specifically the canonical family of GM4.7.1; GM4.7.5 is used
with Q>=4, the checked exception exclusion and an F-stable parabolic.
The maps below are not asserted to exist for arbitrary abstract groups.
The cover trace is restriction along the actual fixed-point map, which is
not assumed surjective. Field/normalizer covariance uses its separately
cited ordinary-isogeny clause, not GM4.7.1(6), and is not asserted here.
No Xi/W, matched pair, final character map or chosen-character occurrence
is supplied. Actual root/finite-form/HC dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalCanonicalPrincipalFamilyR57
open Representation PartitionJordanStringsR3

variable {G H C A : Type} [Group G] [Group H] [Group C] [Group A]
  (E : Set (Irr G)) (UH : Set (Irr H)) (UC : Set (Irr C)) (UA : Set (Irr A))
  (J : E ≃ UH) (cover : UH ≃ UC) (product : UC ≃ UA × UA)
  (partitions : UA ≃ PartitionOf 5)

/-- The four actual maps, in their original direction. -/
def labelEquiv : E ≃ PartitionOf 5 × PartitionOf 5 :=
  ((J.trans cover).trans product).trans (Equiv.prodCongr partitions partitions)

/-- The ordinary character family is constructed by the inverse map. -/
def characters (pair : PartitionOf 5 × PartitionOf 5) : Irr G :=
  ((labelEquiv E UH UC UA J cover product partitions).symm pair).val

/-- Membership, injectivity and exhaustion all come from that SAME map. -/
theorem original_family :
    (∀ pair, characters E UH UC UA J cover product partitions pair ∈ E) ∧
    Function.Injective (characters E UH UC UA J cover product partitions) ∧
    ∀ chi : Irr G, chi ∈ E → ∃ pair,
      characters E UH UC UA J cover product partitions pair = chi := by
  refine ⟨fun pair => ((labelEquiv E UH UC UA J cover product partitions).symm pair).property,
    ?_, ?_⟩
  · intro x y h
    apply (labelEquiv E UH UC UA J cover product partitions).symm.injective
    exact Subtype.ext h
  · intro chi hchi
    refine ⟨labelEquiv E UH UC UA J cover product partitions ⟨chi, hchi⟩, ?_⟩
    exact congrArg Subtype.val
      ((labelEquiv E UH UC UA J cover product partitions).symm_apply_apply ⟨chi, hchi⟩)

variable [Fintype G] [Fintype A]
  (q : C →* H) (e : C ≃* A × A)
  (hcover : ∀ (u : UH) (c : C), (cover u).val c = u.val (q c))
  (hproduct : ∀ (u : UC) (c : C), u.val c =
    (product u).1.val (e c).1 * (product u).2.val (e c).2)
  (B : Subgroup A)
  (hprincipal : ∀ u : UA, characterInnerProduct (u.val : A → ℂ)
    (inducedCharacterFunction B (fun _ => (1 : ℂ))) ≠ 0)
  (P : Subgroup G) {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (rho : Representation ℂ P V)
  (hHC : ∀ chi : E,
    characterInnerProduct (chi.val : G → ℂ) (inducedCharacterFunction P rho.character) =
      characterInnerProduct (fun x : A × A => (cover (J chi)).val (e.symm x))
        (fun x : A × A =>
          inducedCharacterFunction B (fun _ => (1 : ℂ)) x.1 *
          inducedCharacterFunction B (fun _ => (1 : ℂ)) x.2))

include hcover hproduct hprincipal hHC in
/-- The prescribed character has its own canonical pair, literal cover
trace and a nonzero intertwiner into the original coinduced representation.
No independently selected ordinary constituent is identified with chi. -/
theorem original_given_principal (chi : Irr G) (hchi : chi ∈ E) :
    ∃ pair : PartitionOf 5 × PartitionOf 5,
      characters E UH UC UA J cover product partitions pair = chi ∧
      (∀ c : C, (J ⟨chi, hchi⟩).val (q c) =
        (partitions.symm pair.1).val (e c).1 *
          (partitions.symm pair.2).val (e c).2) ∧
      ∃ f : IntertwiningMap chi.realization.representation
        (Representation.coind P.subtype rho), f ≠ 0 := by
  let u := cover (J ⟨chi, hchi⟩)
  let pair := labelEquiv E UH UC UA J cover product partitions ⟨chi, hchi⟩
  have htrace : (fun x : A × A => u.val (e.symm x)) =
      (fun x : A × A => (product u).1.val x.1 * (product u).2.val x.2) := by
    funext x
    rw [hproduct, e.apply_symm_apply]
  have hocc : characterInnerProduct (chi : G → ℂ)
      (inducedCharacterFunction P rho.character) ≠ 0 := by
    rw [hHC ⟨chi, hchi⟩]
    change characterInnerProduct (fun x : A × A => u.val (e.symm x)) _ ≠ 0
    rw [htrace, characterInnerProduct_externalProduct]
    exact mul_ne_zero (hprincipal (product u).1) (hprincipal (product u).2)
  refine ⟨pair, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val
      ((labelEquiv E UH UC UA J cover product partitions).symm_apply_apply ⟨chi, hchi⟩)
  · intro c
    change (J ⟨chi, hchi⟩).val (q c) =
      (partitions.symm (partitions (product u).1)).val (e c).1 *
        (partitions.symm (partitions (product u).2)).val (e c).2
    rw [partitions.symm_apply_apply, partitions.symm_apply_apply]
    exact (hcover (J ⟨chi, hchi⟩) c).symm.trans (hproduct u c)
  · apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      chi.realization.representation (Representation.coind P.subtype rho)).mp
    change characterInnerProduct chi.realization.character
      (Representation.coind P.subtype rho).character ≠ 0
    rw [chi.realization_character, coind_character_eq_inducedCharacterFunction]
    exact hocc

end Feit.E8OriginalCanonicalPrincipalFamilyR57
