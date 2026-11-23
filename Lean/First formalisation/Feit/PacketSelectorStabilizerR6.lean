import Feit.SelectorStabilizerGeometryR2
import Feit.VirtualFiberProductTransport

/-! Actual restriction-pairing covariance and the unique-packet selector
stabilizer. The concrete subgroup supplement and packet preservation are
explicit remaining geometric hypotheses, not literature inputs. -/

noncomputable section
namespace Feit.PacketSelectorStabilizerR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

variable {N : Type} [Group N] [Finite N] (U : Subgroup N)

theorem pairing_covariance (chi : Irr N) (eta : Irr U)
    (a : BKNT.subgroupAutomorphisms U) :
    characterInnerProduct (Irr.automorphism (restrictionHom U a) eta : U → ℂ)
      (fun u => Irr.automorphism a.val chi u.val)=
      characterInnerProduct (eta : U → ℂ) (fun u => chi u.val) := by
  rw [show (Irr.automorphism (restrictionHom U a) eta : U → ℂ)=
    (fun u => eta ((restrictionHom U a).symm u)) from funext (Irr.automorphism_apply _ _)]
  simp only [Irr.automorphism_apply]
  exact VirtualFiberProduct.pairing_comp_equiv (restrictionHom U a).symm
    (eta : U → ℂ) (fun u => chi u.val)

theorem fixed_of_packet_unique (chi : Irr N) (eta : Irr U) (S : Set (Irr U))
    (hmult : characterInnerProduct (eta : U → ℂ) (fun u => chi u.val)=1)
    (hunique : ∀ beta ∈ S,
      characterInnerProduct (beta : U → ℂ) (fun u => chi u.val)=1 → beta=eta)
    (a : BKNT.subgroupAutomorphisms U) (hchi : Irr.automorphism a.val chi=chi)
    (hpacket : Irr.automorphism (restrictionHom U a) eta ∈ S) :
    Irr.automorphism (restrictionHom U a) eta=eta := by
  have hp := pairing_covariance U chi eta a
  rw [hchi,hmult] at hp
  exact hunique _ hpacket hp

theorem full_innerProduct (chi : Irr N) (eta : Irr U) (S : Set (Irr U))
    (hmult : characterInnerProduct (eta : U → ℂ) (fun u => chi u.val)=1)
    (hunique : ∀ beta ∈ S,
      characterInnerProduct (beta : U → ℂ) (fun u => chi u.val)=1 → beta=eta)
    (hpacket : ∀ a : BKNT.subgroupAutomorphisms U,
      Irr.automorphism a.val chi=chi → Irr.automorphism (restrictionHom U a) eta ∈ S)
    (hfactor : ∀ a : automorphisms chi, ∃ n : N,
      ∃ b : BKNT.subgroupAutomorphisms U, a.val=MulAut.conj n*b.val) :
    InnerProduct (automorphisms chi) (lowerAutomorphisms chi U eta) := by
  intro a
  obtain ⟨n,b,hab⟩ := hfactor a
  have hn : MulAut.conj n ∈ automorphisms chi := inner_le_automorphisms chi ⟨n,rfl⟩
  have hb := (automorphisms chi).mul_mem ((automorphisms chi).inv_mem hn) a.property
  rw [hab,inv_mul_cancel_left] at hb
  have hb' : Irr.automorphism b.val chi=chi := hb
  have he := fixed_of_packet_unique U chi eta S hmult hunique b hb' (hpacket b hb')
  refine ⟨n,⟨b.val,?_,⟩,hab⟩
  exact ⟨⟨b,he,rfl⟩,hb⟩

end Feit.PacketSelectorStabilizerR6
