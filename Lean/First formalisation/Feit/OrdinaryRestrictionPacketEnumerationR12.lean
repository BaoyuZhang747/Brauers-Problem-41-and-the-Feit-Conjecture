import Feit.OrdinaryFiniteCharacterExpansionR6
import Feit.OrdinaryCyclicPacketSumR6

/-! Distinct explicit restriction summands enumerate the actual packet.
No cyclic quotient, supplied enumeration or multiplicity theorem is used. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryRestrictionPacketEnumerationR12

variable {G I : Type} [Group G] [Finite G] [Fintype I]
  (N : Subgroup G) (rho : Irr G) (chi : I → Irr N)
  (hinj : Function.Injective chi)
  (hres : ∀ n : N, rho n.val = ∑ i, chi i n)

include hres in
theorem pairing_restriction (theta : Irr N) :
    characterInnerProduct (theta : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) =
      ∑ i, if chi i = theta then (1 : ℂ) else 0 := by
  have hf : (rho : G → ℂ) ∘ N.subtype = fun n => ∑ i, chi i n := funext hres
  rw [hf]
  have hs : characterInnerProduct (theta : N → ℂ) (fun n => ∑ i, chi i n) =
      ∑ i, characterInnerProduct (theta : N → ℂ) (chi i : N → ℂ) := by
    unfold characterInnerProduct
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ =>
    OrdinaryFiniteCharacterExpansionR6.irreducible_pairing theta (chi i))

include hinj hres in
theorem liesAbove_iff (theta : Irr N) :
    Irr.LiesAbove N.subtype theta rho ↔ ∃ i, chi i = theta := by
  change characterInnerProduct (theta : N → ℂ)
    ((rho : G → ℂ) ∘ N.subtype) ≠ 0 ↔ _
  rw [pairing_restriction N rho chi hres]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun he => hn ⟨i, he⟩)
  · rintro ⟨i, rfl⟩
    simpa only [hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
      (one_ne_zero : (1 : ℂ) ≠ 0)

def enumeration : I ≃ OrdinaryCyclicPacketSumR6.Packet N rho :=
  Equiv.ofBijective
    (fun i => ⟨chi i, (liesAbove_iff N rho chi hinj hres (chi i)).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
      intro theta
      obtain ⟨i, hi⟩ := (liesAbove_iff N rho chi hinj hres theta.val).mp theta.property
      exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem enumeration_val (i : I) :
    (enumeration N rho chi hinj hres i).val = chi i := rfl

end Feit.OrdinaryRestrictionPacketEnumerationR12
