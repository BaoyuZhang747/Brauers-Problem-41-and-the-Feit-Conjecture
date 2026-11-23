import Feit.E6TwistedTwoDegreeFixedR45
import Feit.CyclotomicConjugation

/-! The four original Harish--Chandra constituents are nonreal because
conjugation exchanges their two disjoint inducing series. Only conjugation
of the actual lower characters and the ordinary induction equations enter;
individual nonreality is proved by irreducible character orthogonality. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalHCNonrealR51
open OrdinaryFiniteCharacterExpansionR6

variable {G : Type} [Group G] [Fintype G]

theorem constituent_of_two_sum (eta zeta chi psi : Irr G)
    (hsum : (fun g => eta g + zeta g) = fun g => chi g + psi g) :
    eta = chi ∨ eta = psi := by
  classical
  apply TwoConstituentDegreeRecognitionR16.eq_left_or_right_of_pairing
    chi psi eta (fun g => chi g + psi g) rfl
  rw [← hsum]
  have hadd : characterInnerProduct (eta : G → ℂ) (fun g => eta g + zeta g) =
      characterInnerProduct (eta : G → ℂ) (eta : G → ℂ) +
      characterInnerProduct (eta : G → ℂ) (zeta : G → ℂ) := by
    unfold characterInnerProduct
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  rw [hadd, irreducible_pairing, irreducible_pairing]
  simp only [if_pos rfl]
  split_ifs <;> norm_num

theorem original_hc_nonreal (P : Subgroup G) (rho : Bool → Irr P)
    (chi : Bool → Bool → Irr G)
    (hInd : ∀ i, inducedCharacterFunction P (rho i : P → ℂ) =
      fun g => chi i false g + chi i true g)
    (hconj : ∀ i p, star (rho i p) = rho (!i) p)
    (hinjective : Function.Injective (fun k : Bool × Bool => chi k.1 k.2))
    (hG : BrauerRealisationInput G) (i b : Bool) :
    ¬ (∀ g, star (chi i b g) = chi i b g) := by
  let conjugated := fun j => Irr.galoisConjugate hG closureConjugation (chi i j)
  have hvalues (j : Bool) (g : G) : conjugated j g = star (chi i j g) := by
    simp only [conjugated, Irr.galoisConjugate_apply, closureConjugation_coe,
      Irr.closureValue_coe]
  have hsum : (fun g => conjugated false g + conjugated true g) =
      fun g => chi (!i) false g + chi (!i) true g := by
    funext g
    rw [hvalues, hvalues, ← star_add]
    change star (chi i false g + chi i true g) = _
    rw [← congrFun (hInd i) g]
    have hc := inducedCharacterFunction_coefficient_conjugate P (rho i : P → ℂ)
      complexConjugationRat g
    change star (inducedCharacterFunction P (rho i : P → ℂ) g) =
      inducedCharacterFunction P (fun p => star (rho i p)) g at hc
    rw [hc, show (fun p => star (rho i p)) = (rho (!i) : P → ℂ) from funext (hconj i)]
    exact congrFun (hInd (!i)) g
  have hmember : conjugated b = chi (!i) false ∨ conjugated b = chi (!i) true := by
    cases b
    · exact constituent_of_two_sum _ _ _ _ hsum
    · apply constituent_of_two_sum (conjugated true) (conjugated false)
        (chi (!i) false) (chi (!i) true)
      simpa only [add_comm] using hsum
  intro hreal
  have he : conjugated b = chi i b := by
    apply Irr.ext
    intro g
    exact (hvalues b g).trans (hreal g)
  rcases hmember with hm | hm
  · have hi := congrArg Prod.fst (hinjective (a₁ := (i,b)) (a₂ := (!i,false)) (he.symm.trans hm))
    cases i <;> cases hi
  · have hi := congrArg Prod.fst (hinjective (a₁ := (i,b)) (a₂ := (!i,true)) (he.symm.trans hm))
    cases i <;> cases hi

end Feit.E8NonsplitOriginalHCNonrealR51
