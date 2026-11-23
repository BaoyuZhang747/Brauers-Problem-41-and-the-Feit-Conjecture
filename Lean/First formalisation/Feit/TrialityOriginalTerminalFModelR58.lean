import Feit.EvenDOriginalDLVarietyR57
import Mathlib.Logic.Basic

/-! Fix the actual terminal-F model before selecting theta or its corrected root.
Changing only the positive intermediate endomorphism keeps the SAME G/U/i,
parabolic/Levi maps and Levi-product isomorphism. The terminal image is chosen
from i followed by F, using the existing precise affine-image input.
The corrected-power equation identifies the later originalModel with this
fixed model, so dependent published induction agrees by equality transport.
No equality of induction outcomes, original model inhabitant, radical
comparison or positive-Frobenius automorphism is a premise or conclusion.
The original caller retains its algebraic-over-finite-base applicability. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalTerminalFModelR58
open AlgebraicSchemeActionR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open EvenDTrialityA1CubedImageSourceR55 EvenDTrialityA1CubedQuotientSourceR55
open GeneralReductiveDLSourceR57

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Replace only the intermediate positive map, keeping all actual carriers. -/
def withEnd {k : Type} [Field k] (D : Data k) (psi : End D.G) : Data k where
  U := D.U
  G := D.G
  i := D.i
  psi := psi
  hi := D.hi
  hft := D.hft
  hqc := D.hqc
  haff := D.haff
  hImage := D.hImage

variable {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  (D : Data k) (F : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E : ParabolicData (F := F0) D F hQuotient)

/-- Reindex the SAME parabolic data; no parabolic or Levi product is reselected. -/
def parabolicWithEnd (psi : End D.G) :
    ParabolicData (F := F0) (withEnd D psi) F hQuotient where
  P := E.P
  M := E.M
  iP := E.iP
  iU := E.iU
  iM := E.iM
  factor := E.factor
  sigmaM := E.sigmaM
  reductive := E.reductive
  parabolicVariety := E.parabolicVariety
  leviVariety := E.leviVariety
  closedP := E.closedP
  closedM := E.closedM
  complete := E.complete
  radical := E.radical
  leviProduct := E.leviProduct
  leviProduct_apply := E.leviProduct_apply
  positiveFrobenius := E.positiveFrobenius
  stableLevi := E.stableLevi
  finiteUpper := E.finiteUpper
  finiteLower := E.finiteLower

/-- This model depends on the literal terminal map i followed by F,
not on the intermediate endomorphism used to reach that terminal map. -/
def terminalModel : Model F0 k := by
  let I := chosenImage k D.i (D.i ≫ F) D.hi D.hft D.hqc D.haff D.hImage
  exact {
    G := D.G
    P := E.P
    U := D.U
    M := E.M
    J := I.J
    iP := E.iP
    iU := E.iU
    iM := E.iM
    sigma := F
    sigmaM := E.sigmaM
    j := I.j
    step := I.step
    reductive := E.reductive
    parabolicVariety := E.parabolicVariety
    leviVariety := E.leviVariety
    closedP := E.closedP
    closedM := E.closedM
    parabolicQuotient := closedQuotient k E.iP E.closedP D.hft D.hqc D.haff hQuotient
    complete := E.complete
    radical := E.radical
    leviProduct := E.leviProduct
    leviProduct_apply := E.leviProduct_apply
    positiveFrobenius := E.positiveFrobenius
    stableLevi := E.stableLevi
    closedImage := I.closed
    imageFactorization := by
      simpa only [← Category.assoc, E.factor] using I.factorization.symm
    imageIdeal := by
      simpa only [← Category.assoc, E.factor] using (I.kernel D.haff).symm
    finiteUpper := E.finiteUpper
    finiteLower := E.finiteLower }

private theorem originalModel_eq_terminalModel
    (r : ℕ) (hpower : D.psi ^ (r + 1) = F) :
    originalModel D r F hpower hQuotient E = terminalModel D F hQuotient E := by
  subst F
  rfl

/-- The later corrected-root model is the fixed preselection terminal-F model. -/
theorem original_model_withEnd_eq
    (psi : End D.G) (r : ℕ) (hpower : psi ^ (r + 1) = F) :
    originalModel (withEnd D psi) r F hpower hQuotient
      (parabolicWithEnd D F hQuotient E psi) = terminalModel D F hQuotient E := by
  exact (originalModel_eq_terminalModel (withEnd D psi) F hQuotient
    (parabolicWithEnd D F hQuotient E psi) r hpower).trans rfl

/-- Equality of the actual model transports the dependent published operator.
This supplies no new equality-of-induction hypothesis. -/
theorem original_induction_withEnd_eq
    (psi : End D.G) (r : ℕ) (hpower : psi ^ (r + 1) = F)
    (P : PublishedSource (F := F0) (K := k)) :
    P.induction (originalModel (withEnd D psi) r F hpower hQuotient
      (parabolicWithEnd D F hQuotient E psi)) =
      P.induction (terminalModel D F hQuotient E) := by
  exact eq_of_heq (congr_arg_heq P.induction
    (original_model_withEnd_eq D F hQuotient E psi r hpower))

end Feit.TrialityOriginalTerminalFModelR58
