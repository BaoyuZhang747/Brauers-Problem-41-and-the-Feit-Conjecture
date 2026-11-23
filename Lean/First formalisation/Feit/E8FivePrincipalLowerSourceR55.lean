import Feit.CyclicLiftInvariantExtensionR31
import Feit.CarterSourceFieldCharacterR15
import Feit.CarterRepresentativeDefectR15
import Feit.LinearCharacters

/-! The split order-five principal-series lower model on its original torus.
The actual positive field action and corrected normalizer action are kept
separate: their inverse exponents fix the SAME order-five linear character.
The finite cyclic extension theorem then constructs Xi on the SAME Fin 1
space. Neither lower-character fixation, Xi nor its restriction is an input.
Actual torus duality/normalizer power identifications and full E8 population
remain original application obligations, not new published theorem inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FivePrincipalLowerSourceR55

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftInflatedSourceR14 (lowerAction)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

/-- Invert the two possible primitive residues modulo five. -/
def inverseExponent (p : ℕ) : ℕ := if p % 5 = 2 then 3 else 2

private theorem inverseExponent_residue (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) :
    (p * inverseExponent p) % 5 = 1 := by
  rcases hp with hp | hp
  · norm_num [inverseExponent, hp, Nat.mul_mod]
  · norm_num [inverseExponent, hp, Nat.mul_mod]

private theorem line_inverse_power {L : Type*} [Group L]
    (lam : L →* ℂˣ) (hlam : orderOf lam = 5)
    (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) (l : L) :
    lam l ^ (p * inverseExponent p) = lam l := by
  have h : lam ^ (p * inverseExponent p) = lam := by
    calc
      lam ^ (p * inverseExponent p) =
          lam ^ ((p * inverseExponent p) % orderOf lam) :=
        (pow_mod_orderOf lam _).symm
      _ = lam := by
        rw [hlam, inverseExponent_residue p hp]
        apply MonoidHom.ext
        intro x
        exact pow_one (lam x)
  exact DFunLike.congr_fun h l

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 5)
  (hp : p % 5 = 2 ∨ p % 5 = 3)
  (hFp : ∀ l : C.levi ∅, lam (F.phiLevi ∅ l) = lam l ^ p)
  (hN : ∀ l : C.levi ∅,
    lam (CarterMovingLeviEquivR15.leviEquiv C hBN hroot u ∅ ∅ hu l) =
      lam l ^ inverseExponent p)

include hlam hp hFp hN in
/-- The same literal n-phi lift fixes the actual principal torus character. -/
theorem original_principal_fixed :
    ∀ l : C.levi ∅,
      (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character
        (lowerAction F.phi (C.levi ∅) (C.representative u) (F.levi_map ∅)
          (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot ∅ u hu) l) =
      (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character l := by
  intro l
  rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    CarterSourceFieldCharacterR15.lowerAction_apply C hBN hroot F ∅ u hu,
    hN, hFp, ← pow_mul]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (line_inverse_power lam hlam p hp l)

/-- No proper subset of the empty simple system exists. -/
theorem principal_cuspidal : Cuspidal C ∅ (linearCharacterRepresentation lam) := by
  intro J hJ
  exact (Finset.not_ssubset_empty J hJ).elim

include hlam hp hFp hN in
/-- Construct the actual lower extension before any Hecke constituent choice.
The representative may have a nontrivial torus defect; only u^r=1 is used. -/
theorem exists_original_principal_lower_extension
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) :
    Cuspidal C ∅ (linearCharacterRepresentation lam) ∧
    ∃ Xi : Representation ℂ (carrier F.phi (C.levi ∅) (C.representative u))
        (Fin 1 → ℂ),
      ∀ l : C.levi ∅,
        Xi (lowerHom F.phi (C.levi ∅) (C.representative u) l) =
          linearCharacterRepresentation lam l := by
  refine ⟨principal_cuspidal C lam, ?_⟩
  apply CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi ∅) (C.representative u) (F.levi_map ∅)
    (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot ∅ u hu)
    r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C ∅ u r hweyl)
    (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam)
  exact original_principal_fixed C hBN hroot F u hu lam hlam hp hFp hN

end Feit.E8FivePrincipalLowerSourceR55
