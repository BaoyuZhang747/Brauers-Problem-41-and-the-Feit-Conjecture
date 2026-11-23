import Feit.TypeA4PairWeylRootSignsR23
import Mathlib.Data.Finset.Card

/-! The actual positive-root inversion count changes by one under right
multiplication by an original simple reflection. No equality with minimum
word length or Coxeter presentation is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylInversionCountR23
open TypeA4PairRootDatumR21 TypeA4PairActualWeylR21 TypeA4PairWeylRootSignsR23
attribute [local instance] TypeA4PairRootFiniteR21.finite_root

def inversionSet (w : datum.weylGroup) : Finset Root :=
  letI : Fintype Root := Fintype.ofFinite Root
  Finset.univ.filter (fun r => Positive r ∧ ¬ Positive (datum.weylGroupToPerm w r))

def inversionCount (w : datum.weylGroup) : ℕ := (inversionSet w).card

theorem mem_inversionSet (w : datum.weylGroup) (r : Root) :
    r ∈ inversionSet w ↔ Positive r ∧ ¬ Positive (datum.weylGroupToPerm w r) := by
  simp only [inversionSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem simple_mem_inversionSet (w : datum.weylGroup) (i : Fin 8) :
    basisRoot i ∈ inversionSet w ↔ ¬ Positive (datum.weylGroupToPerm w (basisRoot i)) := by
  simp only [mem_inversionSet, positive_simple, true_and]

theorem simple_mem_mul_inversionSet (w : datum.weylGroup) (i : Fin 8) :
    basisRoot i ∈ inversionSet (w * simpleWeyl i) ↔
      Positive (datum.weylGroupToPerm w (basisRoot i)) := by
  rw [simple_mem_inversionSet, map_mul, Equiv.Perm.mul_apply]
  change ¬ Positive (datum.weylGroupToPerm w (negRoot (basisRoot i))) ↔ _
  rw [weyl_negRoot, positive_negRoot_iff, not_not]

theorem inversionSet_erase_simple_image (w : datum.weylGroup) (i : Fin 8) :
    ((inversionSet (w * simpleWeyl i)).erase (basisRoot i)).image
      (reflectionPerm (basisRoot i)) = (inversionSet w).erase (basisRoot i) := by
  have hs : datum.weylGroupToPerm (simpleWeyl i) = reflectionPerm (basisRoot i) := rfl
  have hinv (r : Root) : reflectionPerm (basisRoot i) (reflectionPerm (basisRoot i) r) = r :=
    (reflectionPerm (basisRoot i)).apply_symm_apply r
  ext r
  simp only [Finset.mem_image, Finset.mem_erase, mem_inversionSet]
  constructor
  · rintro ⟨s, ⟨hsne, hspos, hsneg⟩, rfl⟩
    refine ⟨simple_reflection_ne_of_positive i s hspos,
      simple_reflection_positive i s hspos hsne, ?_⟩
    simpa only [map_mul, Equiv.Perm.mul_apply, hs] using hsneg
  · rintro ⟨hrne, hrpos, hrneg⟩
    refine ⟨reflectionPerm (basisRoot i) r,
      ⟨simple_reflection_ne_of_positive i r hrpos,
        simple_reflection_positive i r hrpos hrne, ?_⟩, hinv r⟩
    simpa only [map_mul, Equiv.Perm.mul_apply, hs, hinv] using hrneg

theorem inversionSet_erase_card (w : datum.weylGroup) (i : Fin 8) :
    ((inversionSet (w * simpleWeyl i)).erase (basisRoot i)).card =
      ((inversionSet w).erase (basisRoot i)).card := by
  rw [← inversionSet_erase_simple_image w i]
  exact (Finset.card_image_of_injective _ (reflectionPerm (basisRoot i)).injective).symm

theorem inversionCount_mul_simple_of_positive (w : datum.weylGroup) (i : Fin 8)
    (hp : Positive (datum.weylGroupToPerm w (basisRoot i))) :
    inversionCount (w * simpleWeyl i) = inversionCount w + 1 := by
  have h0 : basisRoot i ∉ inversionSet w := by
    rw [simple_mem_inversionSet]
    exact not_not_intro hp
  have h1 : basisRoot i ∈ inversionSet (w * simpleWeyl i) :=
    (simple_mem_mul_inversionSet w i).mpr hp
  change (inversionSet (w * simpleWeyl i)).card = (inversionSet w).card + 1
  rw [← Finset.card_erase_add_one h1, inversionSet_erase_card,
    Finset.erase_eq_of_notMem h0]

theorem inversionCount_mul_simple_of_not_positive (w : datum.weylGroup) (i : Fin 8)
    (hp : ¬ Positive (datum.weylGroupToPerm w (basisRoot i))) :
    inversionCount (w * simpleWeyl i) + 1 = inversionCount w := by
  have h0 : basisRoot i ∉ inversionSet (w * simpleWeyl i) := by
    rw [simple_mem_mul_inversionSet]
    exact hp
  have h1 : basisRoot i ∈ inversionSet w := (simple_mem_inversionSet w i).mpr hp
  have hc := inversionSet_erase_card w i
  rw [Finset.erase_eq_of_notMem h0] at hc
  change (inversionSet (w * simpleWeyl i)).card + 1 = (inversionSet w).card
  rw [hc, Finset.card_erase_add_one h1]

end Feit.TypeA4PairWeylInversionCountR23
