import Feit.E8OriginalCentralTwistR49
import Feit.InductionIrreducibility
import Feit.OrdinaryTwistDeterminant

/-! The original real-odd lower character is the actual induction of the
same central linear twist of the selected unipotent character. Series
covariance and disjointness are consumed through the existing central-twist
source. A lift in the positive fixed normalizer and C_G(s)=X derive inertia;
the retained ordinary induction theorem then constructs lambda. The positive
quotient surjectivity is the preceding Lang deduction, not a cited outcome.
The same-label/Jordan source application is still a separate original join. -/

noncomputable section
namespace Feit.E8RealOddOriginalInductionR50
open E8OriginalCentralTwistR49

variable {M P A G : Type*} [Group M] [Fintype M]
  [Group P] [Group A] [Group G]
  (C : Subgroup M) [C.Normal]
  (v : OrdinaryIrreducibleCharacter C) (epsilon : C →* ℂˣ)

def beta : OrdinaryIrreducibleCharacter C := v.twist epsilon

@[simp] theorem beta_character (c : C) :
    (beta C v epsilon).character c = (epsilon c : ℂ) * v.character c :=
  OrdinaryIrreducibleCharacter.twist_character v epsilon c

variable
  (source : Source (T := G) (conjugationAction C)
    (Irr.ofOrdinary (beta C v epsilon)) (Irr.ofOrdinary v))
  (qMinus : M →* A) (hkerMinus : qMinus.ker = C)
  (qPlus : P →* A) (hqPlus : Function.Surjective qPlus)
  (j : P →* G) (X : Subgroup G)
  (hkerPlus : qPlus.ker = X.comap j)
  (hcentral : X = Subgroup.centralizer ({source.parameter} : Set G))
  (hmove : ∀ (b : M) (a : P), qPlus a = qMinus b →
    source.move b source.parameter = (j a)⁻¹ * source.parameter * j a)

include source hkerMinus hqPlus hkerPlus hcentral hmove

/-- A lower stabilizer element has a matching positive rational lift.
Fixing beta fixes its central series parameter, hence the lift lies in X. -/
theorem original_inertia (b : M)
    (hb : ∀ c : C, (beta C v epsilon).character (conjugationAction C b c) =
      (beta C v epsilon).character c) : b ∈ C := by
  have hstab : b ∈ stabilizer (conjugationAction C)
      (Irr.ofOrdinary (beta C v epsilon)) := hb
  have hparameter := original_parameter_fixed (conjugationAction C)
    (Irr.ofOrdinary (beta C v epsilon)) (Irr.ofOrdinary v) source b hstab
  obtain ⟨a, ha⟩ := hqPlus (qMinus b)
  rw [hmove b a ha] at hparameter
  have hcomm : j a * source.parameter = source.parameter * j a := by
    have h := congrArg (fun z : G => j a * z) hparameter
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h.symm
  have haX : j a ∈ X := by
    rw [hcentral]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm
  have hqa : qPlus a = 1 := by
    change a ∈ qPlus.ker
    rw [hkerPlus]
    exact haX
  rw [← hkerMinus]
  exact ha.symm.trans hqa

/-- Convert the source's direct-conjugation convention to the inverse
conjugation used by the literal induction sum. -/
theorem original_outside_separation (b : M) (hb : b ∉ C) :
    (NormalInductionCriterion.conjugate C (beta C v epsilon) b).character ≠
      (beta C v epsilon).character := by
  intro heq
  have hfix (c : C) :
      (beta C v epsilon).character (conjugationAction C b⁻¹ c) =
        (beta C v epsilon).character c := by
    have hsame : conjugationAction C b⁻¹ c =
        NormalInductionCriterion.normalConjugation C b c := by
      apply Subtype.ext
      simp only [conjugationAction_apply_coe,
        NormalInductionCriterion.normalConjugation_coe, inv_inv]
    rw [hsame]
    exact congrFun heq c
  have hinv := original_inertia C v epsilon source qMinus hkerMinus
    qPlus hqPlus j X hkerPlus hcentral hmove b⁻¹ hfix
  exact hb (by simpa only [inv_inv] using C.inv_mem hinv)

/-- Select the actual ordinary irreducible lambda with the prescribed
induced character function; neither lambda nor its irreducibility is input. -/
theorem exists_original_induced :
    ∃ lambda : OrdinaryIrreducibleCharacter M,
      lambda.character = inducedCharacterFunction C (beta C v epsilon).character := by
  have hsep := original_outside_separation C v epsilon source qMinus hkerMinus
    qPlus hqPlus j X hkerPlus hcentral hmove
  exact ⟨ordinaryInduced C (beta C v epsilon) hsep,
    ordinaryInduced_character C (beta C v epsilon) hsep⟩

set_option pp.maxSteps 20000 in
#check beta
set_option pp.maxSteps 20000 in
#check beta_character
set_option pp.maxSteps 20000 in
#check original_inertia
set_option pp.maxSteps 20000 in
#check original_outside_separation
set_option pp.maxSteps 20000 in
#check exists_original_induced

end Feit.E8RealOddOriginalInductionR50
