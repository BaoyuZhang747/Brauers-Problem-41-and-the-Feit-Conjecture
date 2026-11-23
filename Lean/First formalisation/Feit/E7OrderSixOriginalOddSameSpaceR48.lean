import Feit.OddDualityTheorem
import Feit.CyclicAutomorphismCharacters
import Feit.CyclicNormalEquivalenceTransportR24

/-! Construct the faithful order-six normal/field representation on the
SAME prescribed irreducible normal carrier. Odd duality supplies the unique
real rational extension character; the retained equivalence transport aligns
its normal matrices exactly. No extension, preferred basis or common return
is assumed. Original character rationality and field invariance are supplied
by the already-derived nine-character theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalOddSameSpaceR48
open Representation CyclicAutomorphismAmbient

variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (phi : MulAut N) (rho : Irr N)
  (R : Representation ℂ N V) [IsIrreducible R]
  (hR : R.character=(rho : N → ℂ))
  (hQ : rho.field=⊥) (hinv : ∀ n : N, rho (phi n)=rho n)
  (hodd : Odd (orderOf phi)) (hA : BrauerRealisationInput (Ambient phi))

include hR hQ hinv hodd hA in
theorem original_odd_on_same_space :
    ∃ U : Representation ℂ (Ambient phi) V,
      (∀ n : N, U (SemidirectProduct.inl n)=R n) ∧
      characterField U.character=⊥ ∧ IsIrreducible U := by
  have hoddQ : Odd (Nat.card (Ambient phi ⧸ normal phi)) := by
    rw [quotient_card]
    exact hodd
  have hreal : ∀ n : normal phi, star (normalCharacter phi rho n)=normalCharacter phi rho n := by
    intro n
    have hmem : rho ((normalEquiv phi).symm n) ∈ (⊥ : IntermediateField ℚ ℂ) := by
      rw [← hQ]
      exact mem_characterField (rho : N → ℂ) _
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hmem
    rw [normalCharacter_apply,← hc]
    simp
  obtain ⟨Z,_,hfield,_⟩ := CharacterExtensions.unique_real_extension
    (normal phi) (normalCharacter phi rho) hoddQ hA
    (normalCharacter_invariant phi rho hinv) hreal
  let E := Z.val.realization.representation
  let R0 := E.comp (SemidirectProduct.inl : N →* Ambient phi)
  have hZ (n : N) : Z.val (SemidirectProduct.inl n)=rho n := by
    simpa only [normalEquiv_val,normalCharacter_apply,MulEquiv.symm_apply_apply]
      using Z.property (normalEquiv phi n)
  have hchar : R.character=Representation.character R0 := by
    funext n
    rw [hR]
    change rho n=Z.val.realization.character (SemidirectProduct.inl n)
    rw [Irr.realization_character,hZ]
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left R R0 hchar
  let U := CyclicNormalEquivalenceTransportR24.extension phi R0 R e E
  have hU : ∀ n, U (SemidirectProduct.inl n)=R n :=
    CyclicNormalEquivalenceTransportR24.extension_inl phi R0 R e E (fun _ => rfl)
  have hc : U.character=(Z.val : Ambient phi → ℂ) :=
    (Representation.char_iso
      (CyclicNormalEquivalenceTransportR24.extensionEquiv phi R0 R e E)).symm.trans
      Z.val.realization_character
  have hZQ : Z.val.field=⊥ := hfield.trans ((normalCharacter_field phi rho).trans hQ)
  have hUQ : characterField U.character=⊥ := by rw [hc]; exact hZQ
  letI : IsIrreducible E := Z.val.realization.irreducible
  exact ⟨U,hU,hUQ,CyclicNormalEquivalenceTransportR24.extension_irreducible phi R0 R e E⟩

end Feit.E7OrderSixOriginalOddSameSpaceR48
