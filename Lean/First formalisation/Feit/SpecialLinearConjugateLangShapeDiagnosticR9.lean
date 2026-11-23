import Feit.HomogeneousLangExplicitComparisonIdentityR9
import Feit.SpecialLinearConjugateLangGeometryR8
import Feit.SpecialLinearConjugateStrictQuotientR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8
import Feit.SpecialLinearLangGeometryR8
import Feit.HomogeneousConjugateLangR8

import Lean


/-! Work-only bounded syntax inventory. No Kernel.isDefEq, native check,
declaration acceptance bypass, or conclusion claim occurs here. -/
open Lean Elab Command Term Meta

private def shapeHead (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"const:{n}/levels:{ls.length}/args:{e.getAppNumArgs}"
  | .fvar id => s!"fvar:{id.name}/args:{e.getAppNumArgs}"
  | .sort l => s!"sort:{l}"
  | .forallE n _ _ _ => s!"forall:{n}"
  | .lam n _ _ _ => s!"lambda:{n}"
  | .proj n idx _ => s!"projection:{n}.{idx}"
  | .bvar idx => s!"bound:{idx}"
  | .mvar id => s!"mvar:{id.name}"
  | .letE n _ _ _ _ => s!"let:{n}"
  | .lit _ => "literal"
  | .mdata _ _ => "metadata"
  | .app _ _ => "application"

private def shapeSpine (e : Expr) : String :=
  let args := e.getAppArgs
  let shown := (args.toList.take 8).map shapeHead
  s!"{shapeHead e}; first8argheads={shown}; approxDepth={e.approxDepth}; hash={hash e}"

elab "#comparison_shape " t:term : command => do
  runTermElabM fun _ => do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar || e.hasLevelMVar || e.hasSorry then
      throwError "Unresolved metavariables or elaboration recovery term; shape inventory refused"
    let out ← IO.getStdout
    out.putStrLn s!"COMPARISON_SHAPE_BEGIN head={shapeHead e}"
    out.flush
    let args := e.getAppArgs
    let mut ft ← inferType e.getAppFn
    for idx in [:args.size] do
      if !ft.isForall then ft ← whnf ft
      match ft with
      | .forallE n domain body _ =>
        let domain ← instantiateMVars domain
        let actual ← instantiateMVars (← inferType args[idx]!)
        out.putStrLn s!"ARG {idx} {n} syntax_equal={actual == domain}"
        out.putStrLn s!" EXPECTED {shapeSpine domain}"
        out.putStrLn s!" ACTUAL   {shapeSpine actual}"
        out.flush
        ft := body.instantiate1 args[idx]!
      | _ => throwError "Expected dependent binder at argument {idx}"
    out.putStrLn s!"RESULT {shapeSpine ft}"
    out.putStrLn "COMPARISON_SHAPE_END"
    out.flush

/-! The actual Cp-conjugate Lang variety of the source ordered SL radical.
Its two subgroup inclusions are the source U and its Frobenius image, both
followed by the SAME inner(C). The ambient word is the target Frobenius.
The full scheme isomorphism and both quotient/orbit projections are derived;
no target-weight Levi identification or induction comparison is supplied. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateLangShapeDiagnosticR9
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 SpecialLinearStrictAlgebraicR8
open SpecialLinearStrictPolynomialR8 HomogeneousQuotientOrbitR8

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (I : Type) [Fintype I] [DecidableEq I]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell] (r : ℕ)
  (hq : Nat.card F=ell^r) (e p : Equiv.Perm I) (b : Bool) (w : I → ℤ)
  (C : GeneralLinearGroup I L)
  (hC : permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) b C=C*permutationUnit L p)
  (i₀ : I) (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "v" => targetWeight I w b p
local notation "i" => SpecialLinearStrictAlgebraicR8.inclusion L I w
local notation "j" => SpecialLinearStrictAlgebraicR8.inclusion L I v
local notation "ic" => SpecialLinearConjugateStrictQuotientR8.inclusion L I w C
local notation "jc" => SpecialLinearConjugateStrictQuotientR8.inclusion L I v C
local notation "a" => SpecialLinearInnerSchemeR8.schemeIso L I C
local notation "hi" => SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I w
local notation "hj" => SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion L I v
local notation "hic" => SpecialLinearConjugateStrictQuotientR8.inclusion_isClosedImmersion L I w C
local notation "hjc" => SpecialLinearConjugateStrictQuotientR8.inclusion_isClosedImmersion L I v C
local notation "hft" => ambient_locallyOfFiniteType L I
local notation "hqc" => ambient_quasiCompact L I
local notation "haff" => ambient_isAffine L I
local notation "Q" => SpecialLinearStrictQuotientR8.quotientData L I w hQuotient
local notation "R" => SpecialLinearStrictQuotientR8.quotientData L I v hQuotient
local notation "Qc" => SpecialLinearConjugateStrictQuotientR8.quotientData L I w C hQuotient
local notation "Rc" => SpecialLinearConjugateStrictQuotientR8.quotientData L I v C hQuotient
local notation "W" => intersectionQuotient L i j hi hj hft hqc haff hQuotient
local notation "Wc" => intersectionQuotient L ic jc hic hjc hft hqc haff hQuotient
local notation "O" => canonicalOrbit L i j hi hj hft hqc haff hQuotient Q R
local notation "Oc" => canonicalOrbit L ic jc hic hjc hft hqc haff hQuotient Qc Rc
local notation "hO" => canonicalOrbit_square L i j hi hj hft hqc haff hQuotient Q R
local notation "hOc" => canonicalOrbit_square L ic jc hic hjc hft hqc haff hQuotient Qc Rc
local notation "phi" => SpecialLinearPolynomialSchemeR8.word L I ell r b p
local notation "phic" => SpecialLinearPolynomialSchemeR8.word L I ell r b e
local notation "u" => SpecialLinearStrictPolynomialSchemeR8.word L I ell w r b p
local notation "hu" => SpecialLinearStrictPolynomialSchemeR8.inclusion_square L I ell w r b p
local notation "hF" => SpecialLinearFrobeniusConjugacySchemeR8.scheme_square F L I ell r hq e p b C hC

#comparison_shape
  HomogeneousLangExplicitComparisonR9.comparison L
    (G := ambientGroup L I) (G' := ambientGroup L I)
    (H := strictGroup L I w) (J := strictGroup L I v)
    i j a ic jc rfl rfl Q R Qc Rc W Wc O Oc hO hOc phi phic u hu
    (Feit.SpecialLinearConjugateLangR8.inclusion_square F L I ell r hq e p b w C hC) hF
    (SpecialLinearConjugateStrictQuotientR8.quotientComparison L I w C hQuotient)

end Feit.SpecialLinearConjugateLangShapeDiagnosticR9
