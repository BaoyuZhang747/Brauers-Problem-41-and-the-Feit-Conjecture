import Feit.CarterOriginalNormalizedHeckeInputR28
import Feit.CarterGammaFieldPowerInputR28
import Feit.HeckeIntertwinerScalarDescentR18
import Feit.HeckeEvaluationAlgebraR18

/-! The exact cited normalized supported family gives the positive evaluator
on the SAME original operators. Its field exponents are extracted from the
separate original q-power input. No rational square root, replacement family,
character label, longest scalar or raw opposition norm is supplied here. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaOriginalFieldEvaluatorR28
open Representation CoxeterHeckePresentationR2

private theorem parameter_eq_of_odd {S E : Type*} [AddCommGroup E] [Module ℂ E]
    (M : CoxeterMatrix S) (t : S → Module.End ℂ E) (param : S → ℚ)
    (hp : ∀ i, 1 < param i)
    (hquad : ∀ i, t i * t i = ((param i : ℂ) - 1) • t i + (param i : ℂ) • 1)
    (hLI : ∀ i, LinearIndependent ℂ ![t i, 1])
    (hbraid : ∀ i j, word t (CoxeterSystem.braidWord M i j) =
      word t (CoxeterSystem.braidWord M j i)) :
    ∀ i j, ¬Even (M i j) → param i = param j := by
  intro i j hij
  have hb := hbraid i j
  change word t (CoxeterSystem.alternatingWord i j (M i j)) =
    word t (CoxeterSystem.alternatingWord j i (M j i)) at hb
  rw [M.symmetric j i] at hb
  have hline : ∃ c : ℂˣ,
      word t (CoxeterSystem.alternatingWord i j (M i j)) =
        (c : ℂ) • word t (CoxeterSystem.alternatingWord j i (M i j)) := by
    exact ⟨1, by simpa only [Units.val_one, one_smul] using hb⟩
  exact (HeckeEndAlternatingLinesR18.alternating_eq t param hp hquad hLI
    i j (M i j) hline).2 hij

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 InvolutionWordLengthR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open CarterOriginalNormalizedHeckeInputR28 CarterGammaFieldPowerInputR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)

local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho

/-- A single exponent family and evaluator on the prescribed original A_i.
The authentic finite-field/HC interpretation of both cited inputs remains
explicit background. The returned generator equality is literal. -/
theorem exists_same_exponents_and_evaluation {k : Type*} [Field k] [Fintype k]
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hSource : NormalizedSupportedFamily C hBN hroot hgeo longest J hJ rho T hT hlin A param)
    (hPower : PositiveIntegralFieldPowers (Fintype.card k) param) :
    ∃ (a : T → ℕ)
      (Psi : CoxeterHeckePresentationR2.Algebra ℂ M
        (fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i) →ₐ[ℂ] IntertwiningMap R R),
      (∀ i, 0 < a i) ∧
      (∀ i, param i = (Fintype.card k : ℚ) ^ a i) ∧
      (∀ i j, ¬Even (M i j) → a i = a j) ∧
      (∀ i j, IsConj ((cs).simple i) ((cs).simple j) → a i = a j) ∧
      (∀ i, Psi (generator ℂ M (fun j => ((Fintype.card k : ℝ) : ℂ) ^ a j) i) = A i) := by
  obtain ⟨_, _, hp, hquad, hLI, hbraid⟩ := hSource
  have hodd : ∀ i j, ¬Even (M i j) → param i = param j :=
    parameter_eq_of_odd M (fun i => (A i).toLinearMap) param hp hquad hLI hbraid
  obtain ⟨a, ha, hparam, haodd, haconj⟩ :=
    exists_same_exponents (cs) (Fintype.card k) Fintype.one_lt_card param hPower hodd
  let q : T → ℂ := fun i => ((Fintype.card k : ℝ) : ℂ) ^ a i
  have hparamC (i : T) : (param i : ℂ) = q i := by
    dsimp only [q]
    exact_mod_cast hparam i
  have hpoly (i : T) :
      ((A i).toLinearMap - algebraMap ℂ
          (Module.End ℂ (CarterOriginalCommutantInterfaceR25.carrier
            C (standardGeometry C hgeo) J hJ rho)) (q i)) *
        ((A i).toLinearMap + 1) = 0 := by
    exact HeckeEvaluationAlgebraR18.quadratic_relation ((A i).toLinearMap) (q i)
      (by simpa only [hparamC i] using hquad i)
  let Psi := HeckeIntertwinerScalarDescentR18.evaluation ℂ M q R A hpoly hbraid
  refine ⟨a, Psi, ha, hparam, haodd, haconj, ?_⟩
  intro i
  exact HeckeIntertwinerScalarDescentR18.evaluation_generator ℂ M q R A hpoly hbraid i

end Feit.CarterGammaOriginalFieldEvaluatorR28
