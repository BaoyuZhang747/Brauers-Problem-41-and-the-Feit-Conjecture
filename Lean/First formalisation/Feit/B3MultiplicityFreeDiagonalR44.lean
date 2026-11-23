import Feit.VirtualDeterminant

/-! The actual regular-embedding restriction excludes diagonal fixation.
GM 2.6.14--22 supplies multiplicity-freeness of this GSpin restriction.
The original two-term restriction identity then forces distinct constituents:
diagonal fixation would give coefficient two in the same character lattice.
The literal restriction and its source applicability remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MultiplicityFreeDiagonalR44

theorem diagonal_noninvariance
    {N H : Type*} [Group N] [Fintype N] [Group H] [Finite H]
    (M : Subgroup H) (spin : N ≃* M) (Theta : Irr H)
    (delta : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (R : VirtualCharacter N)
    (hR : ∀ n, R.character n = Theta (spin n : H))
    (hMultiplicity : ∀ chi : Irr N, R chi ≤ 1)
    (hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n))) :
    ¬ ∀ n, rho.character (delta n) = rho.character n := by
  classical
  intro hfix
  let chi := Irr.ofOrdinary rho
  have he : R = Finsupp.single chi 1 + Finsupp.single chi 1 := by
    apply VirtualCharacter.character_injective
    funext n
    rw [VirtualCharacter.character_add]
    simp only [Pi.add_apply, VirtualCharacter.character_single, Int.cast_one, one_mul]
    rw [hR, hrestriction]
    simp only [spin.symm_apply_apply]
    change rho.character n + rho.character (delta n) = rho.character n + rho.character n
    rw [hfix]
  have hb := hMultiplicity chi
  rw [he] at hb
  norm_num at hb

end Feit.B3MultiplicityFreeDiagonalR44
