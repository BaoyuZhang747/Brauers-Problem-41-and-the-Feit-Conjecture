import Feit.CyclicSubgroupCanonicalGeneratorR6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The actual linear finite graph-field word group C2 times Cf. Excluding the
pure graph element gives an injective field projection and a cyclic subgroup.
This is a finite word calculation, separate from any outer automorphism theorem. -/

noncomputable section
open scoped Classical
namespace Feit.LinearGraphFieldWordsR6
open Subgroup

abbrev Cyclic (f : ℕ) := Multiplicative (ZMod f)
abbrev Outer (f : ℕ) := Cyclic 2 × Cyclic f

def graph (f : ℕ) : Outer f := (Multiplicative.ofAdd 1,1)
def field (f : ℕ) : Outer f := (1,Multiplicative.ofAdd 1)
def word (f d k : ℕ) : Outer f := graph f^d*field f^k

theorem graph_coordinate_cases (x : Cyclic 2) : x=1 ∨ x=Multiplicative.ofAdd (1:ZMod 2) := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

def fieldProjection (f : ℕ) (E : Subgroup (Outer f)) : E →* Cyclic f :=
  (MonoidHom.snd (Cyclic 2) (Cyclic f)).comp E.subtype

theorem fieldProjection_injective (f : ℕ) (E : Subgroup (Outer f)) (hno : graph f∉E) :
    Function.Injective (fieldProjection f E) := by
  apply (fieldProjection f E).ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  have hs : x.val.2=1 := hx
  rcases graph_coordinate_cases x.val.1 with h | h
  · exact Prod.ext h hs
  · have he : x.val=graph f := Prod.ext h hs
    exact False.elim (hno (he ▸ x.property))

theorem subgroup_cyclic (f : ℕ) (E : Subgroup (Outer f)) (hno : graph f∉E) : IsCyclic E :=
  isCyclic_of_injective (fieldProjection f E) (fieldProjection_injective f E hno)

theorem subgroup_card_dvd (f : ℕ) (E : Subgroup (Outer f)) (hno : graph f∉E) : Nat.card E ∣ f := by
  have hh := card_dvd_of_injective (fieldProjection f E) (fieldProjection_injective f E hno)
  change Nat.card E∣Nat.card (ZMod f) at hh
  simpa only [Nat.card_zmod] using hh

theorem cyclic_order (f : ℕ) : orderOf (Multiplicative.ofAdd (1:ZMod f))=f :=
  ZMod.addOrderOf_one f

theorem word_power (f d k r : ℕ) : word f d k^r=word f (d*r) (k*r) := by
  simp only [word,mul_pow,←pow_mul]

theorem word_coordinates (f d k : ℕ) :
    word f d k=(Multiplicative.ofAdd (d:ZMod 2),Multiplicative.ofAdd (k:ZMod f)) := by
  apply Prod.ext <;> simp [word,graph,field,←ofAdd_nsmul,nsmul_eq_mul]

end Feit.LinearGraphFieldWordsR6
