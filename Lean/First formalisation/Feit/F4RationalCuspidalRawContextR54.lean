import Feit.AxiomGate
import Feit.F4RationalCuspidalFullActorR54

/-! A separate exact raw-data context for the rational cuspidal F4 route.
Only the twelve antecedents are packed using Lean's existing PSigma utility.
The retained consumer is applied internally; no relation/upper/pair/function
returning one is a field. This module is new and has no prior native pass. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.F4RationalCuspidalRawContextR54
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open G2PlusEvenFixedSubgroupR30 F4CoxeterCoefficientRowsR30
open F4FullWeightFamilySelectionR32 F4HeckeFourierPolynomialSumsR32
open F4RationalCuspidalRawConclusionR32
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

namespace RawSyntax
open Lean Meta Elab Term

/-- These are precisely the twelve antecedents of the pinned public caller. -/
def rawNames : Array Name :=
  #[`D, `thetaK, `M, `hM, `raw, `htrace, `hA, `hH, `hN2, `hQ2, `htheta, `hcompare]

def rejectUnresolved (e : Expr) : TermElabM Unit := do
  if e.hasMVar || e.hasLevelMVar || e.hasLooseBVars ||
      e.hasSorry || e.hasSyntheticSorry then
    throwError "Raw context expression contains unresolved variables or placeholders"

def checkedCaller (stx : Syntax) : TermElabM Expr := do
  let caller ← elabTermEnsuringType stx none (catchExPostpone := false)
  synthesizeSyntheticMVarsNoPostponing
  let caller ← instantiateMVars caller
  rejectUnresolved caller
  unless caller.getAppFn.isConstOf
      ``Feit.F4RationalCuspidalFullActorR54.from_full_weight_families do
    throwError "Raw context requires the exact passed F4 rational caller"
  return caller

/-- Inspect the exact first twelve binders, and return only their PSigma type.
The residual Nonempty relation is inspected but never stored. -/
def contextType (caller : Expr) : TermElabM Expr := do
  let callerType ← inferType caller
  let packed ← forallBoundedTelescope callerType (some 12) fun xs rest => do
    unless xs.size = 12 do
      throwError "Expected exactly twelve raw antecedent binders"
    for i in [:12] do
      let decl ← xs[i]!.fvarId!.getDecl
      unless decl.userName = rawNames[i]! do
        throwError "Raw antecedent binder order changed"
    let rest ← whnf rest
    unless rest.isAppOf ``Nonempty do
      throwError "The twelve raw antecedents must end at the same Nonempty relation"
    ArgsPacker.Unary.packType xs
  let packed ← instantiateMVars packed
  rejectUnresolved packed
  let packedSort ← whnf (← inferType packed)
  match packedSort with
  | .sort _ => return packed
  | _ => throwError "Packed raw context is not a type"

syntax (name := rawContextSyntax) "f4_raw_context% " term : term
syntax (name := rawApplySyntax) "f4_raw_apply% " term " using_raw " term : term

@[term_elab rawContextSyntax]
def elabRawContext : TermElab := fun stx _ => do
  contextType (← checkedCaller stx[1])

@[term_elab rawApplySyntax]
def elabRawApply : TermElab := fun stx _ => do
  let `(f4_raw_apply% $base:term using_raw $packed:term) := stx
    | throwError "Malformed raw context application"
  let caller ← checkedCaller base
  let domain ← contextType caller
  let values ← elabTermEnsuringType packed (some domain) (catchExPostpone := false)
  synthesizeSyntheticMVarsNoPostponing
  let values ← instantiateMVars values
  rejectUnresolved values
  let unary ← ArgsPacker.Unary.uncurry rawNames caller
  let result ← instantiateMVars (mkApp unary values)
  rejectUnresolved result
  return result

end RawSyntax

/-- The exact twelve raw inputs, with their dependencies preserved. -/
def RawContext
  (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
  (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed (pointEnd L sigma0) (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
  (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
  (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
  (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
    chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
  (row : Fin 3)
  (models : F4RationalCuspidalGlobalR31.Models
    (sigma := pointEnd L sigma0) (hr := hr)
      (root f hr (decide (row = 0)))) {B : Type*} :=
  f4_raw_context% (F4RationalCuspidalFullActorR54.from_full_weight_families
    F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models (B := B))

/-- Consume only the same raw context using the actually passed public caller. -/
theorem from_rawContext
  (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
  (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed (pointEnd L sigma0) (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
  (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
  (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
  (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
    chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
  (row : Fin 3)
  (models : F4RationalCuspidalGlobalR31.Models
    (sigma := pointEnd L sigma0) (hr := hr)
      (root f hr (decide (row = 0)))) {B : Type*}
  (rawContext : RawContext F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models (B := B)) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma0) (2 * f))
      chi.realization (characterStabilizer chi)) := by
  exact f4_raw_apply% (F4RationalCuspidalFullActorR54.from_full_weight_families
    F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models (B := B)) using_raw rawContext

end Feit.F4RationalCuspidalRawContextR54
