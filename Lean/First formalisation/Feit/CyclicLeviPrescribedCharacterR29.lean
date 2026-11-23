import Feit.CyclicLeviCharacterLineR28
import Feit.OriginalCoefficientQuotientReturnR15

/-! A chosen lower character extension on the prescribed original rho space.
The same character X is transported by one representation equivalence; no
new extension existence or coefficient-response input is introduced. -/
noncomputable section
namespace Feit.CyclicLeviPrescribedCharacterR29
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftRestrictionR15 (lowerEquiv)
open OriginalCoefficientQuotientReturnR15 (coordinate coordinate_character)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  {d : ℕ} (rho : Representation ℂ L (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)

set_option Elab.async false

/-- Every chosen extension of the literal lower character is afforded on the
original `Fin d` space, with exact original rho restriction. -/
theorem exists_representation :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∀ X : CharacterExtensions ((lower phi L).subgroupOf (carrier phi L 1))
      (Irr.ofOrdinary (({
        dimension := d, representation := rho, irreducible := hirr } :
          OrdinaryIrreducibleCharacter L).pullbackOfEquiv (lowerEquiv phi L 1).symm)),
    ∃ Xi : Representation ℂ (carrier phi L 1) (Fin d → ℂ),
      (∀ l : L, Xi (lowerHom phi L 1 l) = rho l) ∧
      Xi.character = (X.val : carrier phi L 1 → ℂ) := by
  classical
  letI : Representation.IsIrreducible rho := hirr
  let rho0 : OrdinaryIrreducibleCharacter L :=
    { dimension := d, representation := rho, irreducible := hirr }
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp rho0.degree_pos
  intro X
  let R := X.val.realization.representation
  have hchar : rho.character = Representation.character (R.comp (lowerHom phi L 1)) := by
    funext l
    have hx := X.property (lowerEquiv phi L 1 l)
    change X.val (lowerHom phi L 1 l) =
      rho.character ((lowerEquiv phi L 1).symm (lowerEquiv phi L 1 l)) at hx
    rw [MulEquiv.symm_apply_apply] at hx
    change rho.character l = Representation.character R (lowerHom phi L 1 l)
    exact hx.symm.trans (congrFun (Irr.realization_character X.val) _).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    rho (R.comp (lowerHom phi L 1)) hchar
  let Xi := coordinate e.toLinearEquiv.symm R
  refine ⟨Xi, ?_, ?_⟩
  · intro l
    apply LinearMap.ext
    intro x
    change e.toLinearEquiv.symm
      (R (lowerHom phi L 1 l) (e.toLinearEquiv x)) = rho l x
    have he := Representation.IntertwiningMap.isIntertwining
      rho (R.comp (lowerHom phi L 1)) e.toIntertwiningMap l x
    change e.toLinearEquiv (rho l x) =
      R (lowerHom phi L 1 l) (e.toLinearEquiv x) at he
    rw [← he, e.toLinearEquiv.symm_apply_apply]
  · funext h
    exact (coordinate_character e.toLinearEquiv.symm R h).trans
      (congrFun (Irr.realization_character X.val) h)

#check exists_representation

end Feit.CyclicLeviPrescribedCharacterR29
