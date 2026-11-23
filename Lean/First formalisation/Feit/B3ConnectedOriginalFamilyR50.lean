import Feit.B3ConnectedOriginalSeriesR50
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! The precise original Jordan/regular-series occurrence dictionary identifies
all manuscript characters with the SAME twelve constructed restrictions. The
census is derived from that occurrence and irreducible orthogonality; neither a
label assignment nor a twelve-character outcome is a source input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalFamilyR50
open B3ConnectedOriginalSeriesR50

variable {D P N : Type} [Group D] [Finite D] [Group N] [Finite N]
  (S : Subgroup D) [S.Normal]
  (epsilon : D ⧸ S →* ℂˣ) (hindex : Nat.card (D ⧸ S)=2) (hne : epsilon≠1)
  (J : Bool → Label → Irr D) (hJ : Function.Injective (J false))
  (classOf : Irr D → P) (parameters : Bool → P)
  (hclass : ∀ b i, classOf (J b i)=parameters b)
  (hparam : parameters false≠parameters true)
  (htwist : ∀ i, (J false i).twist (epsilon.comp (QuotientGroup.mk' S))=J true i)
  (pi : N →* S) (hpi : Function.Surjective pi)
  (Z : Subgroup N) (hZ : Z≤pi.ker)

/-- A literal irreducible restriction has exactly its own irreducible
constituent; this consumes the checked restriction, not a source assertion. -/
theorem original_occurrence_iff
    (theta : Label → OrdinaryIrreducibleCharacter N)
    (ht : ∀ i n, (theta i).character n=J false i (pi n))
    (chi : Irr N) (i : Label) :
    Irr.LiesAbove (S.subtype.comp pi) chi (J false i) ↔
      chi=Irr.ofOrdinary (theta i) := by
  classical
  change characterInnerProduct (chi : N → ℂ)
    ((J false i : D → ℂ) ∘ (S.subtype.comp pi))≠0 ↔ _
  have he : ((J false i : D → ℂ) ∘ (S.subtype.comp pi))=
      (Irr.ofOrdinary (theta i) : N → ℂ) := by
    funext n
    exact (ht i n).symm
  rw [he,OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
  by_cases h : Irr.ofOrdinary (theta i)=chi
  · rw [if_pos h]
    constructor
    · intro _
      exact h.symm
    · intro _
      exact one_ne_zero
  · rw [if_neg h]
    constructor
    · intro hh
      exact False.elim (hh rfl)
    · intro hh
      exact False.elim (h hh.symm)

include hindex hne hJ hclass hparam htwist hpi hZ in
/-- Universal original occurrence plus the native restriction result supplies
all twelve original Spin characters, the ten/two partition, and central sign. -/
theorem original_family_twelve (EN : Set (Irr N))
    (hsource : ∀ chi : Irr N, chi∈EN ↔
      ∃ i : Label, Irr.LiesAbove (S.subtype.comp pi) chi (J false i)) :
    ∃ theta : Label → OrdinaryIrreducibleCharacter N,
      (∀ i n, (theta i).character n=J false i (pi n)) ∧
      Function.Injective (fun i => Irr.ofOrdinary (theta i)) ∧
      EN=Set.range (fun i => Irr.ofOrdinary (theta i)) ∧
      Nat.card EN=12 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (principalLabel i))))=10 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (cuspidalLabel i))))=2 ∧
      ∀ chi : Irr N, chi∈EN → ∀ z, z∈Z → chi z=chi 1 := by
  classical
  obtain ⟨theta,ht,hi,h12,h10,h2,hcentral⟩ := original_inflated_twelve
    S epsilon hindex hne J hJ classOf parameters hclass hparam htwist pi hpi Z hZ
  have hEN : EN=Set.range (fun i => Irr.ofOrdinary (theta i)) := by
    ext chi
    rw [hsource]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,((original_occurrence_iff S J pi theta ht chi i).mp hi).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(original_occurrence_iff S J pi theta ht _ i).mpr rfl⟩
  refine ⟨theta,ht,hi,hEN,?_,h10,h2,?_⟩
  · rw [hEN]
    exact h12
  · intro chi hchi z hz
    rw [hEN] at hchi
    obtain ⟨i,rfl⟩ := hchi
    exact hcentral i z hz

set_option pp.maxSteps 20000 in
#check original_occurrence_iff
set_option pp.maxSteps 20000 in
#check original_family_twelve
end Feit.B3ConnectedOriginalFamilyR50
