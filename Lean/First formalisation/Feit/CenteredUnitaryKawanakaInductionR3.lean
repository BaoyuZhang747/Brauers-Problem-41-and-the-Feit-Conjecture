import Feit.CenteredUnitaryKawanakaPairingR3
import Feit.StandardUnitaryInductionR3

/-! Normalized induction of the actual opposition/reference-map trace
character, in the same standard identity-Gram GU for every string family
of a fixed total size. The character is proved equal to the original theta,
and the normalized function is the character of the actual induced eta
representation. This is a finite same-data identity, not a declaration that
the constructed grading satisfies all geometric GGGR hypotheses. -/

noncomputable section
namespace Feit.CenteredUnitaryKawanakaInductionR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryKawanakaPairingR3 CenteredJordanSumR2 MatrixWeightTracePairingR2
open CenteredStandardUnitaryGroupR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def normalTheta : normal F K hquad lengths →* ℂˣ :=
  (CenteredUnitaryKawanakaPairingR3.theta F K hquad lengths p).comp
    (nextSubgroupEquiv F K hquad lengths 1 (by decide)).toMonoidHom

theorem normalTheta_eq : normalTheta F K hquad lengths p =
    CenteredUnitaryThetaRadicalR3.theta F K hquad lengths p := by
  rw [normalTheta, CenteredUnitaryKawanakaPairingR3.theta_eq]
  rfl

variable (n : ℕ) (hsize : ∑ s, lengths s = n)

/-- The actual reference trace character on the literal U2 image in common GU. -/
def inducingTheta : StandardUnitaryInductionR3.normalImage F K hquad lengths n hsize →* ℂˣ :=
  EmbeddedHeisenbergInductionR3.ambientTheta
    (StandardUnitaryInductionR3.inclusion F K hquad lengths n hsize)
    (StandardUnitaryInductionR3.inclusion_injective F K hquad lengths n hsize)
    (normal F K hquad lengths) (normalTheta F K hquad lengths p)

theorem inducingTheta_eq : inducingTheta F K hquad lengths p n hsize =
    StandardUnitaryInductionR3.inducingTheta F K hquad lengths n hsize p := by
  rw [inducingTheta, normalTheta_eq]
  rfl

theorem inducingTheta_reference_formula (v : normal F K hquad lengths) :
    (inducingTheta F K hquad lengths p n hsize
      (StandardUnitaryInductionR3.normalEquiv F K hquad lengths n hsize v) : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p
        (Algebra.trace (ZMod p) F (pairingValue F K hquad lengths
          (nextSubgroupEquiv F K hquad lengths 1 (by decide) v))) := by
  have h := EmbeddedHeisenbergInductionR3.ambientTheta_original
    (StandardUnitaryInductionR3.inclusion F K hquad lengths n hsize)
    (StandardUnitaryInductionR3.inclusion_injective F K hquad lengths n hsize)
    (normal F K hquad lengths) (normalTheta F K hquad lengths p) v
  change inducingTheta F K hquad lengths p n hsize
    (StandardUnitaryInductionR3.normalEquiv F K hquad lengths n hsize v) =
      normalTheta F K hquad lengths p v at h
  rw [h]
  exact CenteredUnitaryKawanakaPairingR3.theta_formula F K hquad lengths p _

def normalizedFamily (g : standardGU F K hquad n) : ℂ :=
  (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
    inducedCharacterFunction (StandardUnitaryInductionR3.normalImage F K hquad lengths n hsize)
      (fun u => (inducingTheta F K hquad lengths p n hsize u : ℂ)) g

theorem normalizedFamily_eq : normalizedFamily F K hquad lengths p n hsize =
    StandardUnitaryInductionR3.induced F K hquad lengths n hsize p := by
  funext g
  rw [normalizedFamily, inducingTheta_eq]
  exact (StandardUnitaryInductionR3.induced_normalized F K hquad lengths n hsize p g).symm

theorem normalizedFamily_transport (g : UnitaryStaircaseInductionR3.GU F K hquad lengths) :
    normalizedFamily F K hquad lengths p n hsize
      (StandardUnitaryInductionR3.ambientEquiv F K hquad lengths n hsize g) =
        inducedCharacterFunction (UnitaryStaircaseInductionR3.guUpper F K hquad lengths)
          (UnitaryStaircaseInductionR3.guEta F K hquad lengths p) g := by
  rw [normalizedFamily_eq]
  exact StandardUnitaryInductionR3.induced_transport F K hquad lengths n hsize p g

theorem inducedRepresentation_character :
    (StandardUnitaryInductionR3.inducedRepresentation F K hquad lengths n hsize p).character =
      normalizedFamily F K hquad lengths p n hsize := by
  rw [normalizedFamily_eq]
  exact StandardUnitaryInductionR3.inducedRepresentation_character F K hquad lengths n hsize p

end Feit.CenteredUnitaryKawanakaInductionR3
