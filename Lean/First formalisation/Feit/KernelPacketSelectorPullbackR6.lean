import Feit.OrdinaryKernelSubgroupCoordinatesR6
import Feit.PacketSelectorChosenFactorR6

/-! The same selected kernel-parabolic character and its whole literal
packet are pulled back to the original subgroup. Multiplicity-one uniqueness
is transported through the proved inclusion square, so a chosen original
packet-preserving factor gives the full stabilizer on the original group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.KernelPacketSelectorPullbackR6
open DeterminantRestrictionCountsR4 OrdinaryKernelSubgroupCoordinatesR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (delta : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : delta.ker=j.range) (P : Subgroup G)

def originalPacketSet (S : Set (Irr (P.subgroupOf delta.ker))) : Set (Irr (P.comap j)) :=
  originalCharacter delta j hj hker P '' S

omit [Finite G] [Finite H] in
theorem original_mem (S : Set (Irr (P.subgroupOf delta.ker)))
    (beta : Irr (P.subgroupOf delta.ker)) (hb : beta∈S) :
    originalCharacter delta j hj hker P beta ∈ originalPacketSet delta j hj hker P S :=
  ⟨beta,hb,rfl⟩

theorem unique_original (theta : Irr H) (selected : Irr (P.subgroupOf delta.ker))
    (S : Set (Irr (P.subgroupOf delta.ker)))
    (hunique : ∀ beta∈S,
      characterInnerProduct (beta : P.subgroupOf delta.ker → ℂ)
        (fun u => kernelCharacter delta j hj hker theta u.val)=1 → beta=selected)
    (eta : Irr (P.comap j)) (heta : eta∈originalPacketSet delta j hj hker P S)
    (hone : characterInnerProduct (eta : P.comap j → ℂ) (fun u => theta u.val)=1) :
    eta=originalCharacter delta j hj hker P selected := by
  obtain ⟨beta,hbeta,rfl⟩ := heta
  apply congrArg (originalCharacter delta j hj hker P)
  apply hunique beta hbeta
  exact (original_pairing delta j hj hker P theta beta).symm.trans hone

theorem full_innerProduct_original (theta : Irr H)
    (selected : Irr (P.subgroupOf delta.ker)) (S : Set (Irr (P.subgroupOf delta.ker)))
    (hmult : characterInnerProduct (selected : P.subgroupOf delta.ker → ℂ)
      (fun u => kernelCharacter delta j hj hker theta u.val)=1)
    (hunique : ∀ beta∈S,
      characterInnerProduct (beta : P.subgroupOf delta.ker → ℂ)
        (fun u => kernelCharacter delta j hj hker theta u.val)=1 → beta=selected)
    (hfactor : ∀ a : automorphisms theta, ∃ n : H,
      ∃ b : BKNT.subgroupAutomorphisms (P.comap j), a.val=MulAut.conj n*b.val ∧
        Irr.automorphism (restrictionHom (P.comap j) b)
          (originalCharacter delta j hj hker P selected) ∈
            originalPacketSet delta j hj hker P S) :
    InnerProduct (automorphisms theta)
      (lowerAutomorphisms theta (P.comap j) (originalCharacter delta j hj hker P selected)) := by
  apply PacketSelectorChosenFactorR6.full_innerProduct (P.comap j) theta
    (originalCharacter delta j hj hker P selected) (originalPacketSet delta j hj hker P S)
  · exact (original_pairing delta j hj hker P theta selected).trans hmult
  · exact unique_original delta j hj hker P theta selected S hunique
  · exact hfactor

end Feit.KernelPacketSelectorPullbackR6
