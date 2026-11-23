import Feit.PacketSelectorStabilizerR6

/-! Only the chosen subgroup-preserving factor needs to preserve the actual
selector packet. This retains the existential ambient lift used to construct
that factor; no covariance of arbitrary subgroup automorphisms is assumed. -/

noncomputable section
namespace Feit.PacketSelectorChosenFactorR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

variable {N : Type} [Group N] [Finite N] (U : Subgroup N)

theorem full_innerProduct (chi : Irr N) (eta : Irr U) (S : Set (Irr U))
    (hmult : characterInnerProduct (eta : U → ℂ) (fun u => chi u.val)=1)
    (hunique : ∀ beta ∈ S,
      characterInnerProduct (beta : U → ℂ) (fun u => chi u.val)=1 → beta=eta)
    (hfactor : ∀ a : automorphisms chi, ∃ n : N,
      ∃ b : BKNT.subgroupAutomorphisms U, a.val=MulAut.conj n*b.val ∧
        Irr.automorphism (restrictionHom U b) eta ∈ S) :
    InnerProduct (automorphisms chi) (lowerAutomorphisms chi U eta) := by
  intro a
  obtain ⟨n,b,hab,hpacket⟩ := hfactor a
  have hn : MulAut.conj n ∈ automorphisms chi := inner_le_automorphisms chi ⟨n,rfl⟩
  have hb := (automorphisms chi).mul_mem ((automorphisms chi).inv_mem hn) a.property
  rw [hab,inv_mul_cancel_left] at hb
  have hb' : Irr.automorphism b.val chi=chi := hb
  have he := PacketSelectorStabilizerR6.fixed_of_packet_unique U chi eta S
    hmult hunique b hb' hpacket
  refine ⟨n,⟨b.val,?_,⟩,hab⟩
  exact ⟨⟨b,he,rfl⟩,hb⟩

end Feit.PacketSelectorChosenFactorR6
