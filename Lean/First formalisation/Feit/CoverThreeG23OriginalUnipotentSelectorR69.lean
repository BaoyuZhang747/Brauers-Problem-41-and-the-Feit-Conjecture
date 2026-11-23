import Mathlib.Lean.Elab.Term
import Feit.G2OriginalKernelCoverR54
import Feit.PrimeCentreNonfaithfulKernelR54
import Feit.CharacterTransport

/-! The identity-series branch for the SAME descended character of 3.G2(3).

The reference boundary is the designated split G2(3) point model with the
exceptional sigma whose square is ordinary F3. Carter13.9 and GM4.5.1/Table4.10
give its six principal and four named cuspidal characters. The raw flag,
primitive projector, Hc2 trace and G2[1] inputs below have the exact simultaneous
standard-model interpretation in source152[9,10,20,21,26,27,39]. They do not
assert that arbitrary finite-model Domain data have type G2.

The constructor sets the R54 character fields to these literal named inputs.
Membership, kernel containment and the quotient-character pullback are derived.
No Data, Member, RawCase, matched pair or sourceCondition outcome is an input.
The actual point-model equivalence to the quotient and the identity-series
hypothesis remain explicit; the isolated/proper-Levi selector is separate. -/

-- Three fixed diagnostic lines at most per initialized compiler lifetime.
-- These bits affect output only; no normal elaboration or check is skipped.
set_option stderrAsMessages false
namespace Feit.CoverThreeG23OriginalUnipotentSelectorR69

private initialize diagnosticSeenR69 : IO.Ref (Bool × Bool × Bool) ←
  IO.mkRef (false, false, false)

private def emitDiagnosticR69 (site : Fin 3) : IO Unit := do
  let shouldEmit ← diagnosticSeenR69.modifyGet fun bits =>
    if site.val = 0 then
      (!bits.1, (true, bits.2))
    else if site.val = 1 then
      (!bits.2.1, (bits.1, true, bits.2.2))
    else
      (!bits.2.2, (bits.1, bits.2.1, true))
  if shouldEmit then
    let message := if site.val = 0 then "FEIT_G23_TYPE_ENTER"
      else if site.val = 1 then "FEIT_G23_TYPE_RETURN"
      else "FEIT_G23_PROOF_ENTRY"
    IO.eprintln message
    (← IO.getStderr).flush

syntax (name := g23TypeFrontierR69) "g23_type_frontier_r69% " term : term

@[term_elab g23TypeFrontierR69]
private def elabG23TypeFrontierR69 : Lean.Elab.Term.TermElab := fun stx expectedType? => do
  liftM (m := IO) (emitDiagnosticR69 0)
  let value ← Lean.Elab.Term.elabTerm stx[1] expectedType?
  liftM (m := IO) (emitDiagnosticR69 1)
  pure value

end Feit.CoverThreeG23OriginalUnipotentSelectorR69

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000

namespace Feit.CoverThreeG23OriginalUnipotentSelectorR69
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
universe u

/-- The fixed order of the three published nontrivial cuspidal eigenlabels. -/
def coxeterLabels {S : Type} [Group S] (minus theta thetaSq : Irr S) : Fin 3 → Irr S :=
  ![minus, theta, thetaSq]

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  [Fintype (fixed (pointEnd L sigma) (2 * 1))]

local notation "S" => fixed (pointEnd L sigma) (2 * 1)
local notation "hr" => (Nat.mul_pos (by decide : 0 < 2) (by decide : 0 < 1))

/-- Precisely cited raw data on ONE designated standard model. This is a
conditional input surface, not a new predicate certifying an arbitrary G2
model. In particular the classification has no original Feit conclusion. -/
structure RawStandardInputs where
  lang : FiniteModelSteinbergGeneralR11.LangStatement
  finiteFixed : FiniteModelSteinbergGeneralR11.FiniteFixedStatement
  domain : FiniteModelSteinbergR11.Domain F L G sigma
  primitive : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL
  flag : FlagGeometry (pointEnd L sigma) 1 hr
  automorphisms : AutomorphismRecognition (pointEnd L sigma) 1 hr
  principal : PrimitiveRecognition (pointEnd L sigma) 1 hr flag (by norm_num)
  group_order : Nat.card S = 3 ^ 6 * (3 ^ 2 - 1) * (3 ^ 6 - 1)
  Borels : Type
  gallery : G2CoxeterOriginalGalleryR29.Geometry (B := Borels) (pointEnd L sigma) 1 hr
  plus : Irr S
  minus : Irr S
  theta : Irr S
  thetaSq : Irr S
  xi : Fin 3 → (cyclotomicField 3)ˣ
  xi_value : ∀ j, ((xi j : cyclotomicField 3) : ℂ) =
    (![-1, (G2FixedSixCharacterR26.zeta3 : ℂ),
      (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2] : Fin 3 → ℂ) j
  coxeter_fields : ∀ j, (coxeterLabels minus theta thetaSq j).field ≤ cyclotomicField 3
  coxeter_cohomology : ∀ j,
    G2OriginalCoxeterConclusionR29.UniformCohomologyInput.{u}
      gallery (xi j) (coxeterLabels minus theta thetaSq j)
  plus_rational : plus.field = ⊥
  plus_invariant : ∀ g, plus (automorphism (pointEnd L sigma) (2 * 1) hr g) = plus g
  plus_odd : G2PlusOddExceptionalInputR29.Input (pointEnd L sigma) 1 hr plus
  principal_extension : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
    DudasMallePrincipalExtensionInputR30.Input C
  stable_lattice : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
    C.SerreLatticeIndependenceInput
  ree_orders : ∀ b : ℕ, 0 < b → Odd b → b ∣ 2 * 1 →
    Nat.card (fixed (pointEnd L sigma) b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1)
  brauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T
  unipotent : Set (Irr S)
  exhaustion : ∀ psi : Irr S, psi ∈ unipotent →
    (∃ l : G2PrincipalSimpleExhaustionR27.Label, psi = principal.character l) ∨
      psi = plus ∨ psi = minus ∨ psi = theta ∨ psi = thetaSq

variable {F L G sigma}

/-- Construct the existing raw branch dictionary with exactly the four named
characters. The impossible even-field clause is discharged at f=1. -/
def data (R : RawStandardInputs.{u} F L G sigma) :
    G2CharacteristicThreeOriginalInputsR54.Data.{u} F L G sigma 1 (by decide) where
  lang := R.lang
  finiteFixed := R.finiteFixed
  domain := R.domain
  primitive := R.primitive
  flag := R.flag
  q_gt_one := by norm_num
  automorphisms := R.automorphisms
  primitiveFlag := R.principal
  group_order := by simpa only [pow_one] using R.group_order
  Borels := R.Borels
  gallery := R.gallery
  xi := R.xi
  xi_values := by
    intro j
    have h := R.xi_value j
    fin_cases j
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  coxeter := coxeterLabels R.minus R.theta R.thetaSq
  coxeter_fields := R.coxeter_fields
  coxeter_cohomology := R.coxeter_cohomology
  plus := R.plus
  plus_rational := R.plus_rational
  plus_invariant := R.plus_invariant
  plus_odd := R.plus_odd
  principal_extension := R.principal_extension
  stable_lattice := R.stable_lattice
  plus_block := by
    intro hEven
    exact False.elim ((by decide : ¬ Even (1 : ℕ)) hEven)
  ree_orders := R.ree_orders
  brauer := R.brauer

/-- Literal field projections prevent an independent label choice. -/
theorem data_labels (R : RawStandardInputs.{u} F L G sigma) :
    (data R).flag = R.flag ∧
      (data R).coxeter = coxeterLabels R.minus R.theta R.thetaSq ∧
      (data R).plus = R.plus := by
  exact ⟨rfl, rfl, rfl⟩

/-- Carter/GM enumeration yields membership in the constructed dictionary;
none of the three-way Member alternatives is separately assumed. -/
theorem member (R : RawStandardInputs.{u} F L G sigma) (psi : Irr S)
    (hpsi : psi ∈ R.unipotent) :
    G2CharacteristicThreeOriginalInputsR54.Member F L G sigma 1 (by decide) (data R) psi := by
  change Principal (pointEnd L sigma) 1 hr R.flag psi ∨
    (∃ j : Fin 3, psi = coxeterLabels R.minus R.theta R.thetaSq j) ∨ psi = R.plus
  rcases R.exhaustion psi hpsi with ⟨l, hl⟩ | hp | hm | ht | hs
  · exact Or.inl ((R.principal.principal_iff psi).mpr ⟨l, hl.symm⟩)
  · exact Or.inr (Or.inr hp)
  · exact Or.inr (Or.inl ⟨0, hm⟩)
  · exact Or.inr (Or.inl ⟨1, ht⟩)
  · exact Or.inr (Or.inl ⟨2, hs⟩)

/-- The prescribed nonfaithful cover character is descended and pulled back
once. Its identity-series membership then constructs the actual quotient
RawCase, retaining the pointwise trace and the SAME model equivalence. -/
theorem original_unipotent_quotient_case
    {N A : Type} [Group N] [Finite N] [Group A] [IsSimpleGroup A]
    (C_N : UniversalPerfectCentralCover N A)
    (hAcenter : Subgroup.center A = ⊥)
    (hcardZ : Nat.card (Subgroup.center N) = 3)
    (rho : OrdinaryIrreducibleCharacter N)
    (hnon : ¬ Function.Injective rho.representation)
    (R : RawStandardInputs.{u} F L G sigma) (e : S ≃* A) :
    g23_type_frontier_r69% (
    let hker := PrimeCentreNonfaithfulKernelR54.projection_kernel_le_two_or_three
      C_N hAcenter rho (Or.inr hcardZ) hnon
    let qchi : Irr A := G2OriginalKernelCoverR54.quotientCharacter C_N rho hker
    let psi : Irr S := Irr.ofOrdinary (qchi.realization.pullbackOfEquiv e)
    psi ∈ R.unipotent →
      (∀ s : S, psi s = qchi (e s)) ∧
      Nonempty (G2OriginalSourceConditionR54.RawCase A qchi)) := by
  run_tac
    liftM (m := IO) (emitDiagnosticR69 2)
  intro hker qchi psi hpsi
  have htrace : ∀ s : S, psi s = qchi (e s) := by
    intro s
    change qchi.realization.character (e s) = qchi (e s)
    exact congrFun qchi.realization_character (e s)
  have hmember := member R psi hpsi
  exact ⟨htrace, ⟨G2OriginalSourceConditionR54.RawCase.characteristicThree
    (data R) hmember e htrace⟩⟩

end Feit.CoverThreeG23OriginalUnipotentSelectorR69
