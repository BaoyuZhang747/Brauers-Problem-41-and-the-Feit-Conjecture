import Feit.OrdinaryPacketAutomorphismR6
import Feit.OrdinaryCyclicPacketRestrictionR6

/-! A chosen actual ambient lift fixing the original normal constituent
forces the ambient irreducible character to a genuine determinant twist.
This follows from the common constituent, Clifford's actual conjugation
orbit and the proved cyclic packet theorem; no parameter covariance is
assumed in this step. -/

noncomputable section
namespace Feit.OrdinaryLiftFixedConstituentR6
open DeterminantRestrictionCountsR4

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (delta : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : delta.ker=j.range)

include delta hj hker in
theorem packets_eq_of_common (rho sigma : Irr G) (chi : Irr H)
    (hchi : Irr.LiesAbove j chi rho) (hchi' : Irr.LiesAbove j chi sigma) :
    {theta : Irr H | Irr.LiesAbove j theta rho}=
      {theta : Irr H | Irr.LiesAbove j theta sigma} := by
  have h1 : Irr.LiesAbove delta.ker.subtype (kernelCharacter delta j hj hker chi) rho := by
    unfold Irr.LiesAbove
    rwa [kernel_pairing]
  have h2 : Irr.LiesAbove delta.ker.subtype (kernelCharacter delta j hj hker chi) sigma := by
    unfold Irr.LiesAbove
    rwa [kernel_pairing]
  apply (DeterminantRestrictionPacketsR5.kernel_packets_eq_iff delta j hj hker rho sigma).mp
  rw [OrdinaryCliffordOrbitR3.constituents_eq_orbit delta.ker rho _ h1,
    OrdinaryCliffordOrbitR3.constituents_eq_orbit delta.ker sigma _ h2]

variable [IsCyclic A] (hsurj : Function.Surjective delta)

include hj hker hsurj in
theorem determinant_twist_of_common (rho sigma : Irr G) (chi : Irr H)
    (hchi : Irr.LiesAbove j chi rho) (hchi' : Irr.LiesAbove j chi sigma) :
    ∃ ell : A →* ℂˣ, sigma=rho.twist (ell.comp delta) :=
  (DeterminantRestrictionPacketsR5.packets_eq_iff_determinant_twist
    delta j hj hker hsurj rho sigma).mp
    (packets_eq_of_common delta j hj hker rho sigma chi hchi hchi')

include hj hker hsurj in
theorem lift_fixed_constituent (rho : Irr G) (chi : Irr H)
    (hchi : Irr.LiesAbove j chi rho) (b : MulAut H) (E : MulAut G)
    (hE : ∀ x, E (j x)=j (b x)) (hfixed : Irr.automorphism b chi=chi) :
    ∃ ell : A →* ℂˣ, Irr.automorphism E rho=rho.twist (ell.comp delta) ∧
      ((Irr.automorphism E rho : G → ℂ) ∘ j)=((rho : G → ℂ) ∘ j) := by
  have hp := OrdinaryPacketAutomorphismR6.restriction_pairing_covariance
    j b E (fun x => (hE x).symm) rho chi
  rw [hfixed] at hp
  have hchi' : Irr.LiesAbove j chi (Irr.automorphism E rho) := by
    change characterInnerProduct (chi : H → ℂ) (fun x => Irr.automorphism E rho (j x)) ≠ 0
    rw [hp]
    exact hchi
  exact OrdinaryCyclicPacketRestrictionR6.exists_twist_restriction_eq
    delta j hj hker hsurj rho (Irr.automorphism E rho)
    (packets_eq_of_common delta j hj hker rho (Irr.automorphism E rho) chi hchi hchi')

end Feit.OrdinaryLiftFixedConstituentR6
