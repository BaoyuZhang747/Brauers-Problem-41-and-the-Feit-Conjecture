import Feit.OrdinarySurjectiveInflationR6
import Feit.OrdinaryCyclicPacketSumR6

/-! Actual normal restriction packets under a commuting square of surjections.
Every constituent upstairs is obtained by literal inflation: existence downstairs
and Clifford conjugacy derive surjectivity of the packet map. No descent,
packet correspondence, cyclicity or character-field equality is supplied. -/

noncomputable section
namespace Feit.OrdinaryInflationPacketsR6
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6

variable {P L : Type} [Group P] [Group L] [Finite P] [Finite L]
  (f : P →* L) (hf : Function.Surjective f)
  (C : Subgroup P) (D : Subgroup L) [C.Normal] [D.Normal]
  (fC : C →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : C, (fC c : L) = f (c : P)) (rho : Irr L)

def packetMap : Packet D rho → Packet C (inflate f hf rho) :=
  fun theta => ⟨inflate fC hfC theta.val,
    (liesAbove_iff f hf C D fC hfC hsquare rho theta.val).mpr theta.property⟩

theorem packetMap_injective :
    Function.Injective (packetMap f hf C D fC hfC hsquare rho) := by
  intro theta eta he
  apply Subtype.ext
  exact inflate_injective fC hfC (congrArg Subtype.val he)

theorem packetMap_surjective :
    Function.Surjective (packetMap f hf C D fC hfC hsquare rho) := by
  intro chi
  obtain ⟨theta, ht⟩ := CyclicRestrictionCountsR4.exists_constituent D.subtype rho
  have hi := (liesAbove_iff f hf C D fC hfC hsquare rho theta).mpr ht
  obtain ⟨p, hp⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate C
    (inflate f hf rho) (inflate fC hfC theta) chi.val hi chi.property
  have hc : Irr.LiesAbove D.subtype
      (Irr.automorphism (MulAut.conjNormal (f p)) theta) rho := by
    change characterInnerProduct _ _ ≠ 0
    rwa [OrdinaryCliffordOrbitR3.pairing_conjugate]
  refine ⟨⟨Irr.automorphism (MulAut.conjNormal (f p)) theta, hc⟩, ?_⟩
  apply Subtype.ext
  change inflate fC hfC (Irr.automorphism (MulAut.conjNormal (f p)) theta) = chi.val
  exact (inflate_conjugate f C D fC hfC hsquare p theta).trans hp

def packetEquiv : Packet D rho ≃ Packet C (inflate f hf rho) :=
  Equiv.ofBijective (packetMap f hf C D fC hfC hsquare rho)
    ⟨packetMap_injective f hf C D fC hfC hsquare rho,
      packetMap_surjective f hf C D fC hfC hsquare rho⟩

@[simp] theorem packetEquiv_apply (theta : Packet D rho) :
    (packetEquiv f hf C D fC hfC hsquare rho theta).val = inflate fC hfC theta.val := rfl

theorem packetEquiv_field (theta : Packet D rho) :
    (packetEquiv f hf C D fC hfC hsquare rho theta).val.field = theta.val.field :=
  inflate_field fC hfC theta.val

theorem packetEquiv_symm_field (chi : Packet C (inflate f hf rho)) :
    ((packetEquiv f hf C D fC hfC hsquare rho).symm chi).val.field = chi.val.field := by
  have he := packetEquiv_field f hf C D fC hfC hsquare rho
    ((packetEquiv f hf C D fC hfC hsquare rho).symm chi)
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

end Feit.OrdinaryInflationPacketsR6
