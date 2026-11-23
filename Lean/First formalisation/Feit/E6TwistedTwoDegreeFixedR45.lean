import Feit.TwoConstituentDegreeRecognitionR16
import Feit.OrdinaryFiniteCharacterExpansionR6
import Feit.UniqueSelectedIrrR2
import Feit.GaloisInduction

/-! The original degree argument in twisted E6 involution Step 4.
The actual sum of the two constituents is preserved, and their degrees
are unequal. Orthogonality then forces each actual character to be fixed.
For coefficient actions, invariance of the original inducing character
passes through the literal induction formula. No individual fixedness or
rationality of the two constituents is an input. The original rank-one
Hecke decomposition and unequal degree calculation remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedTwoDegreeFixedR45
open scoped Classical BigOperators
open OrdinaryFiniteCharacterExpansionR6

variable {G : Type} [Group G] [Finite G]

private theorem pairing_add (eta chi psi : Irr G) :
    characterInnerProduct (eta : G → ℂ) (fun g => chi g + psi g) =
      characterInnerProduct (eta : G → ℂ) (chi : G → ℂ) +
        characterInnerProduct (eta : G → ℂ) (psi : G → ℂ) := by
  unfold characterInnerProduct
  simp only [add_mul, Finset.sum_add_distrib, mul_add]

theorem left_eq_of_sum_and_degree (chi psi eta zeta : Irr G)
    (hdegree : chi.degree ≠ psi.degree) (heta : eta.degree = chi.degree)
    (hsum : (fun g => eta g + zeta g) = fun g => chi g + psi g) : eta = chi := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hnonzero : characterInnerProduct (eta : G → ℂ)
      (fun g => chi g + psi g) ≠ 0 := by
    rw [← hsum, pairing_add, irreducible_pairing, irreducible_pairing]
    simp only [if_pos rfl]
    split_ifs <;> norm_num
  rcases TwoConstituentDegreeRecognitionR16.eq_left_or_right_of_pairing
    chi psi eta (fun g => chi g + psi g) rfl hnonzero with h | h
  · exact h
  · exact False.elim (hdegree (heta.symm.trans (congrArg Irr.degree h)))

theorem domain_fixed (chi psi : Irr G) (hdegree : chi.degree ≠ psi.degree)
    (e : MulAut G) (hsum : ∀ g, chi (e g) + psi (e g) = chi g + psi g) :
    Irr.domainConjugate e chi = chi ∧ Irr.domainConjugate e psi = psi := by
  constructor
  · exact left_eq_of_sum_and_degree chi psi
      (Irr.domainConjugate e chi) (Irr.domainConjugate e psi) hdegree
      (Irr.degree_domainConjugate_r2 e chi) (by
        funext g
        simpa only [Irr.domainConjugate_apply] using hsum g)
  · apply left_eq_of_sum_and_degree psi chi
      (Irr.domainConjugate e psi) (Irr.domainConjugate e chi) hdegree.symm
      (Irr.degree_domainConjugate_r2 e psi)
    funext g
    simpa only [Irr.domainConjugate_apply, add_comm] using hsum g

theorem coefficient_fixed (chi psi : Irr G) (hdegree : chi.degree ≠ psi.degree)
    (hG : BrauerRealisationInput G) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hsum : ∀ g, sigma (chi.closureValue g + psi.closureValue g) =
      chi.closureValue g + psi.closureValue g) :
    Irr.galoisConjugate hG sigma chi = chi ∧ Irr.galoisConjugate hG sigma psi = psi := by
  have hcomplex : (fun g => Irr.galoisConjugate hG sigma chi g +
      Irr.galoisConjugate hG sigma psi g) = fun g => chi g + psi g := by
    funext g
    simpa only [map_add, IntermediateField.coe_add, Irr.closureValue_coe,
      Irr.galoisConjugate_apply] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hsum g)
  constructor
  · exact left_eq_of_sum_and_degree chi psi _ _ hdegree
      (Irr.degree_galoisConjugate_r2 hG sigma chi) hcomplex
  · apply left_eq_of_sum_and_degree psi chi _ _ hdegree.symm
      (Irr.degree_galoisConjugate_r2 hG sigma psi)
    simpa only [add_comm] using hcomplex

theorem induced_two_coefficient_fixed (P : Subgroup G) (lambda : Irr P)
    (chi psi : Irr G) (hdegree : chi.degree ≠ psi.degree)
    (hdecomp : inducedCharacterFunction P (lambda : P → ℂ) =
      fun g => chi g + psi g)
    (hG : BrauerRealisationInput G) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hlambda : ∀ p, sigma (lambda.closureValue p) = lambda.closureValue p) :
    Irr.galoisConjugate hG sigma chi = chi ∧ Irr.galoisConjugate hG sigma psi = psi := by
  have hclosure (g : G) : inducedCharacterFunctionOver P lambda.closureValue g =
      chi.closureValue g + psi.closureValue g := by
    apply Subtype.ext
    rw [cyclotomic_inducedCharacterFunction_coe]
    simpa only [Irr.closureValue_coe, IntermediateField.coe_add] using congrFun hdecomp g
  apply coefficient_fixed chi psi hdegree hG sigma
  intro g
  rw [← hclosure]
  exact cyclotomic_induced_fixed_of_fixed P lambda.closureValue sigma hlambda g

theorem induced_two_rational (P : Subgroup G) (lambda : Irr P)
    (chi psi : Irr G) (hdegree : chi.degree ≠ psi.degree)
    (hdecomp : inducedCharacterFunction P (lambda : P → ℂ) =
      fun g => chi g + psi g)
    (hG : BrauerRealisationInput G)
    (hlambda : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) p,
      sigma (lambda.closureValue p) = lambda.closureValue p) :
    chi.field = ⊥ ∧ psi.field = ⊥ := by
  constructor
  · apply le_antisymm ?_ bot_le
    apply (Irr.field_le_iff_galois_fixed_numberField_r2 hG chi ⊥ bot_le).mpr
    intro sigma
    exact (induced_two_coefficient_fixed P lambda chi psi hdegree hdecomp hG sigma.val
      (hlambda sigma.val)).1
  · apply le_antisymm ?_ bot_le
    apply (Irr.field_le_iff_galois_fixed_numberField_r2 hG psi ⊥ bot_le).mpr
    intro sigma
    exact (induced_two_coefficient_fixed P lambda chi psi hdegree hdecomp hG sigma.val
      (hlambda sigma.val)).2

end Feit.E6TwistedTwoDegreeFixedR45
