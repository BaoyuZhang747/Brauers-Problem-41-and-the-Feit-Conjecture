import Feit.C2RegularCentralLineR40
import Feit.FiniteInductionPairingR3
import Feit.ExternalTensor
import Feit.LinearCharacters

/-! The selected Whittaker line retains its exact multiplicity on adjoining
the centre. The central factor is the SAME ordinary character's central
character; no multiplicity on the enlarged subgroup is assumed. -/
noncomputable section
namespace Feit.C2RegularCentralMultiplicityR40

/-- The actual central product transports the original Whittaker multiplicity. -/
theorem induced_pairing_eq {N : Type} [Group N] [Finite N]
    (U : Subgroup N) (rho : OrdinaryIrreducibleCharacter N)
    (lambda : U →* ℂˣ)
    (e : (Subgroup.center N × U) ≃* (Subgroup.center N ⊔ U : Subgroup N))
    (he : ∀ z : Subgroup.center N, ∀ u : U,
      (e (z, u) : N) = (z : N) * (u : N))
    (beta : (Subgroup.center N ⊔ U : Subgroup N) →* ℂˣ)
    (hbeta : ∀ z : Subgroup.center N, ∀ u : U,
      beta (e (z, u)) = rho.centralCharacter z * lambda u) :
    characterInnerProduct rho.character
      (inducedCharacterFunction (Subgroup.center N ⊔ U) (fun m => (beta m : ℂ))) =
    characterInnerProduct rho.character
      (inducedCharacterFunction U (fun u => (lambda u : ℂ))) := by
  classical
  letI : Fintype N := Fintype.ofFinite N
  have hf (V : Subgroup N) (ell : V →* ℂˣ) :
      characterInnerProduct (inducedCharacterFunction V (fun v => (ell v : ℂ)))
        rho.character = characterInnerProduct (fun v => (ell v : ℂ))
          (fun v : V => rho.character (v : N)) := by
    have h := FiniteInductionPairingR3.induced_representation V
      (OrdinaryIrreducibleCharacter.ofLinearCharacter ell).representation rho.representation
    change characterInnerProduct
      (inducedCharacterFunction V (OrdinaryIrreducibleCharacter.ofLinearCharacter ell).character)
      rho.character = characterInnerProduct
        (OrdinaryIrreducibleCharacter.ofLinearCharacter ell).character
        (fun v : V => rho.character (v : N)) at h
    have hell : (OrdinaryIrreducibleCharacter.ofLinearCharacter ell).character =
        (fun v : V => (ell v : ℂ)) :=
      funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell)
    simpa only [hell] using h
  rw [characterInnerProduct_comm rho.character _,
    characterInnerProduct_comm rho.character _, hf, hf]
  have hr (z : Subgroup.center N) (u : U) :
      rho.character (e (z, u) : N) =
        (rho.centralCharacter z : ℂ) * rho.character (u : N) := by
    rw [he]
    change LinearMap.trace ℂ _ (rho.representation ((z : N) * (u : N))) =
      (rho.centralCharacter z : ℂ) * LinearMap.trace ℂ _ (rho.representation (u : N))
    rw [map_mul, rho.representation_center]
    simp only [smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  have hself : characterInnerProduct (fun z => (rho.centralCharacter z : ℂ))
      (fun z => (rho.centralCharacter z : ℂ)) = 1 := by
    let delta := OrdinaryIrreducibleCharacter.ofLinearCharacter rho.centralCharacter
    have hd : delta.character = fun z => (rho.centralCharacter z : ℂ) :=
      funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character rho.centralCharacter)
    rw [← hd]
    letI : Representation.IsIrreducible delta.representation := delta.irreducible
    change characterInnerProduct delta.representation.character delta.representation.character = 1
    rw [characterInnerProduct_eq_finrank,
      Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  calc
    _ = characterInnerProduct
        (fun x : Subgroup.center N × U => (beta (e x) : ℂ))
        (fun x : Subgroup.center N × U => rho.character (e x : N)) :=
      (VirtualFiberProduct.pairing_comp_equiv e
        (fun m => (beta m : ℂ)) (fun m => rho.character (m : N))).symm
    _ = characterInnerProduct
        (fun x : Subgroup.center N × U => (rho.centralCharacter x.1 : ℂ) * (lambda x.2 : ℂ))
        (fun x : Subgroup.center N × U => (rho.centralCharacter x.1 : ℂ) * rho.character (x.2 : N)) := by
      congr 1
      · funext x
        exact congrArg (fun v : ℂˣ => (v : ℂ)) (hbeta x.1 x.2)
      · funext x
        exact hr x.1 x.2
    _ = characterInnerProduct (fun z => (rho.centralCharacter z : ℂ))
          (fun z => (rho.centralCharacter z : ℂ)) *
        characterInnerProduct (fun u => (lambda u : ℂ))
          (fun u : U => rho.character (u : N)) :=
      characterInnerProduct_externalProduct
        (G := Subgroup.center N) (H := U)
        (fun z : Subgroup.center N => (rho.centralCharacter z : ℂ))
        (fun z : Subgroup.center N => (rho.centralCharacter z : ℂ))
        (fun u : U => (lambda u : ℂ))
        (fun u : U => rho.character (u : N))
    _ = _ := by rw [hself, one_mul]

end Feit.C2RegularCentralMultiplicityR40
