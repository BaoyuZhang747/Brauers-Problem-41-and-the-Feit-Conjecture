import Feit.VirtualFiberProduct
import Feit.VirtualMultiplicityCharacter
import Feit.CharacterTransport

/-!
# Literal character and quotient transport for the fibre product

Actual irreducible traces and their integral virtual combinations pull back
along a group isomorphism. Character pairings are preserved by the actual
normal-product isomorphism. Thus the quotient multiplicity character can be
expressed on the prescribed common quotient E, not an unrelated abstract group.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit.VirtualFiberProduct

section Transport
variable {G H : Type*} [Group G] [Group H]

def pullbackIrr (e : G ≃* H) (χ : Irr H) : Irr G :=
  Irr.ofOrdinary (χ.realization.pullback e.toMonoidHom e.surjective)

@[simp] theorem pullbackIrr_apply (e : G ≃* H) (χ : Irr H) (g : G) :
    pullbackIrr e χ g = χ (e g) := by
  change χ.realization.character (e g) = χ (e g)
  rw [χ.realization_character]

@[simp] theorem pullbackIrr_degree (e : G ≃* H) (χ : Irr H) :
    (pullbackIrr e χ).degree = χ.degree := by
  have h := pullbackIrr_apply e χ 1
  rw [Irr.apply_one, map_one, Irr.apply_one] at h
  exact_mod_cast h

def pullbackVirtual (e : G ≃* H) (v : VirtualCharacter H) : VirtualCharacter G :=
  v.mapDomain (pullbackIrr e)

@[simp] theorem pullbackVirtual_zero (e : G ≃* H) :
    pullbackVirtual e 0 = 0 := by simp [pullbackVirtual]

@[simp] theorem pullbackVirtual_add (e : G ≃* H) (v w : VirtualCharacter H) :
    pullbackVirtual e (v + w) = pullbackVirtual e v + pullbackVirtual e w :=
  Finsupp.mapDomain_add

@[simp] theorem pullbackVirtual_single (e : G ≃* H) (χ : Irr H) (n : ℤ) :
    pullbackVirtual e (Finsupp.single χ n) = Finsupp.single (pullbackIrr e χ) n := by
  simp [pullbackVirtual]

theorem pullbackVirtual_character (e : G ≃* H) (v : VirtualCharacter H) (g : G) :
    VirtualCharacter.character (pullbackVirtual e v) g = VirtualCharacter.character v (e g) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n => simp

theorem pullbackVirtual_degree (e : G ≃* H) (v : VirtualCharacter H) :
    VirtualCharacter.degree (pullbackVirtual e v) = VirtualCharacter.degree v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n => simp

/-- Literal finite pairings are unchanged by a genuine group isomorphism. -/
theorem pairing_comp_equiv [Finite G] [Finite H] (e : G ≃* H) (f g : H → ℂ) :
    characterInnerProduct (fun x => f (e x)) (fun x => g (e x)) =
      characterInnerProduct f g := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  unfold characterInnerProduct
  rw [Nat.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ (fun x => by
    change g (e x) * f (e x⁻¹) = g (e x) * f ((e x)⁻¹)
    rw [map_inv])

end Transport

variable {A B E : Type*} [Group A] [Group B] [Group E]
  [Finite A] [Finite B]
variable (πA : A →* E) (πB : B →* E)

/-- The pairing in the normal subgroup is exactly the pairing on the stated
product of kernels, with no replacement of its trace functions. -/
theorem normal_pairing (f g : normal πA πB → ℂ) :
    characterInnerProduct (fun x => f (normalEquiv πA πB x))
      (fun x => g (normalEquiv πA πB x)) = characterInnerProduct f g :=
  pairing_comp_equiv (normalEquiv πA πB) f g

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (R : Representation ℂ (Ambient πA πB) V)
  [Representation.IsIrreducible (R.comp (normal πA πB).subtype)]
variable (hA : Function.Surjective πA) (hB : Function.Surjective πB)

/-- The actual integral multiplicity character on the original common quotient E. -/
def quotientMultiplicity (β : VirtualCharacter (Ambient πA πB)) : VirtualCharacter E :=
  pullbackVirtual (quotientEquiv πA πB hA hB).symm
    (VirtualMultiplicity.characterMap (normal πA πB) R β)

theorem quotientMultiplicity_character_projection
    (β : VirtualCharacter (Ambient πA πB)) (d : Ambient πA πB) :
    VirtualCharacter.character (quotientMultiplicity πA πB R hA hB β) (projection πA πB d) =
      VirtualCharacter.character (VirtualMultiplicity.characterMap (normal πA πB) R β)
        (QuotientGroup.mk' (normal πA πB) d) := by
  rw [quotientMultiplicity, pullbackVirtual_character]
  congr 1
  apply (quotientEquiv πA πB hA hB).injective
  rw [MulEquiv.apply_symm_apply, quotientEquiv_mk]
  rfl

/-- The source's product-kernel multiplicity-one hypothesis gives degree one
on E after the explicit quotient identification. -/
theorem quotientMultiplicity_degree_one (β : VirtualCharacter (Ambient πA πB))
    (hβ : characterInnerProduct
      (fun x : πA.ker × πB.ker => R.character (normalInclusion πA πB x))
      (fun x : πA.ker × πB.ker => VirtualCharacter.character β (normalInclusion πA πB x)) = 1) :
    VirtualCharacter.degree (quotientMultiplicity πA πB R hA hB β) = 1 := by
  rw [quotientMultiplicity, pullbackVirtual_degree]
  apply VirtualMultiplicity.degree_one
  rw [← normal_pairing πA πB]
  exact hβ

end Feit.VirtualFiberProduct
