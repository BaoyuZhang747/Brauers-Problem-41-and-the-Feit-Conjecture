import Feit.AxiomGate
import Feit.ReeEasyOriginalR37
import Feit.ReeCubicOriginalSourceR54
import Feit.G2PlusEvenFixedSubgroupR30

/-! Literal Fin21 population of the original Ree unipotent table. The two
cubic slots contain only the nine antecedents of the passed original caller;
the remaining nineteen rows use the same field-fixed element and character.
No matched pair, return, extension or function returning one is input data.
Actual table/cohomology/model applicability remains an internal obligation. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.ReeFin21PopulationR55
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open ReeCubicOriginalSourceR54
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

namespace RawSyntax
open Lean Meta Elab Term

def rawNames : Array Name :=
  #[`hLang, `hDomain, `z, `hz, `q0, `hq0, `models, `D, `hcompare]

def rejectUnresolved (e : Expr) : TermElabM Unit := do
  if e.hasMVar || e.hasLevelMVar || e.hasLooseBVars ||
      e.hasSorry || e.hasSyntheticSorry then
    throwError "Ree raw context contains unresolved variables or placeholders"

def checkedCaller (stx : Syntax) : TermElabM Expr := do
  let caller ← elabTermEnsuringType stx none (catchExPostpone := false)
  synthesizeSyntheticMVarsNoPostponing
  let caller ← instantiateMVars caller
  rejectUnresolved caller
  unless caller.getAppFn.isConstOf
      ``Feit.ReeCubicOriginalSourceR54.original_cubic_relation do
    throwError "Ree raw context requires the exact passed original cubic caller"
  return caller

/-- The residual Brauer argument and existential conclusion are checked but
never stored. Only the nine preceding raw antecedents form the PSigma type. -/
def contextType (caller : Expr) : TermElabM Expr := do
  let callerType ← inferType caller
  let packed ← forallBoundedTelescope callerType (some 9) fun xs rest => do
    unless xs.size = 9 do
      throwError "Expected exactly nine Ree raw antecedents"
    for i in [:9] do
      let decl ← xs[i]!.fvarId!.getDecl
      unless decl.userName = rawNames[i]! do
        throwError "Ree raw antecedent binder order changed"
    forallBoundedTelescope rest (some 1) fun ys tail => do
      unless ys.size = 1 do
        throwError "Expected the separate universal Brauer argument"
      let decl ← ys[0]!.fvarId!.getDecl
      unless decl.userName = `hBrauer do
        throwError "The residual argument must be hBrauer"
      let tail ← whnf tail
      unless tail.isAppOf ``Exists do
        throwError "The residual result must be the original existential relation"
    ArgsPacker.Unary.packType xs
  let packed ← instantiateMVars packed
  rejectUnresolved packed
  match ← whnf (← inferType packed) with
  | .sort _ => return packed
  | _ => throwError "Packed Ree antecedents do not form a type"

syntax (name := rawContextSyntax) "ree21_raw_context% " term : term
syntax (name := rawApplySyntax) "ree21_raw_apply% " term " using_raw " term : term

@[term_elab rawContextSyntax]
def elabRawContext : TermElab := fun stx _ => do
  contextType (← checkedCaller stx[1])

@[term_elab rawApplySyntax]
def elabRawApply : TermElab := fun stx _ => do
  let `(ree21_raw_apply% $base:term using_raw $packed:term) := stx
    | throwError "Malformed Ree raw context application"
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

def RawCubicContext
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [IsAlgClosed L] [CharP L 2]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (r : ℕ) (hr : 0 < r) (hodd : Odd r)
    [Fintype (fixed (pointEnd L sigma) r)] [Nontrivial (fixed (pointEnd L sigma) r)]
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      ((automorphism (pointEnd L sigma) r hr) ^ 2) r)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi.field = K3)
    (hinv : ∀ s, chi (((automorphism (pointEnd L sigma) r hr) ^ 2) s) = chi s)
    (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3) (e : ℕ) (he : e = 1 ∨ e = 2) :=
  ree21_raw_context% (ReeCubicOriginalSourceR54.original_cubic_relation
    (F := F) (L := L) (G := G) (sigma := sigma) (r := r) (hr := hr) (hodd := hodd)
    (A := A) (chi := chi) (hchi := hchi) (hinv := hinv)
    (zeta := zeta) (hzeta := hzeta) (e := e) (he := he))

theorem from_rawCubicContext
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [IsAlgClosed L] [CharP L 2]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (r : ℕ) (hr : 0 < r) (hodd : Odd r)
    [Fintype (fixed (pointEnd L sigma) r)] [Nontrivial (fixed (pointEnd L sigma) r)]
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      ((automorphism (pointEnd L sigma) r hr) ^ 2) r)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi.field = K3)
    (hinv : ∀ s, chi (((automorphism (pointEnd L sigma) r hr) ^ 2) s) = chi s)
    (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3) (e : ℕ) (he : e = 1 ∨ e = 2)
    (raw : RawCubicContext F L G sigma r hr hodd A chi hchi hinv zeta hzeta e he)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  obtain ⟨P, _⟩ := (ree21_raw_apply% (ReeCubicOriginalSourceR54.original_cubic_relation
    (F := F) (L := L) (G := G) (sigma := sigma) (r := r) (hr := hr) (hodd := hodd)
    (A := A) (chi := chi) (hchi := hchi) (hinv := hinv)
    (zeta := zeta) (hzeta := hzeta) (e := e) (he := he)) using_raw raw) hB
  exact ⟨P⟩

inductive Kind | rational | gaussian | cubic
  deriving DecidableEq

/-- Fin21 uses the published one-based label i.val+1. -/
def rowKind (i : Fin 21) : Kind :=
  match i.val with
  | 18 | 19 => .cubic
  | 4 | 5 | 6 | 7 | 14 | 15 | 16 | 17 => .gaussian
  | _ => .rational

def rowField (i : Fin 21) : IntermediateField ℚ ℂ :=
  match rowKind i with
  | .rational => ⊥
  | .gaussian => cyclotomicField 4
  | .cubic => K3

def cubicIndex (j : Fin 2) : Fin 21 := ⟨18 + j.val, by omega⟩

theorem cubicIndex_kind (j : Fin 2) : rowKind (cubicIndex j) = .cubic := by
  fin_cases j <;> rfl

theorem cubic_index_of_kind (i : Fin 21) (h : rowKind i = .cubic) :
    ∃ j : Fin 2, cubicIndex j = i := by
  have hi : i.val = 18 ∨ i.val = 19 := by
    fin_cases i <;> simp_all [rowKind]
  rcases hi with h18 | h19
  · exact ⟨0, Fin.ext (by simpa [cubicIndex] using h18.symm)⟩
  · exact ⟨1, Fin.ext (by simpa [cubicIndex] using h19.symm)⟩

/-- Only the precise published table, action and unordered cubic phase data.
No realization over the value field is assumed, including on label21. -/
structure TableData {S : Type} [Group S] (phi : MulAut S) (unipotent : Irr S → Prop) where
  row : Fin 21 → Irr S
  exhaustive : ∀ chi, unipotent chi → ∃ i, row i = chi
  field : ∀ i, (row i).field = rowField i
  invariant : ∀ i g, row i (phi g) = row i g
  phase : Fin 2 → ℕ
  phase_valid : ∀ j, phase j = 1 ∨ phase j = 2

theorem cubic_field {S : Type} [Group S] {phi : MulAut S} {unipotent : Irr S → Prop}
    (T : TableData phi unipotent) (j : Fin 2) : (T.row (cubicIndex j)).field = K3 := by
  rw [T.field, rowField, cubicIndex_kind]

/-- Include the literal gamma-fixed element in the same r-th fixed group. -/
def fixedElement {X : Type} [Group X] (sigma : X →* X) (r : ℕ)
    (u : fixed sigma 1) : fixed sigma r :=
  Subgroup.inclusion (G2PlusEvenFixedSubgroupR30.fixed_le_of_dvd sigma (Nat.one_dvd r)) u

theorem fixedElement_order {X : Type} [Group X] (sigma : X →* X) (r : ℕ)
    (u : fixed sigma 1) : orderOf (fixedElement sigma r u) = orderOf u :=
  orderOf_injective
    (Subgroup.inclusion (G2PlusEvenFixedSubgroupR30.fixed_le_of_dvd sigma (Nat.one_dvd r)))
    (Subgroup.inclusion_injective _) u

theorem fixedElement_invariant {X : Type} [Group X] (sigma : X →* X) (r : ℕ)
    (hr : 0 < r) (u : fixed sigma 1) :
    (automorphism sigma r hr ^ 2) (fixedElement sigma r u) = fixedElement sigma r u := by
  have hu : sigma (u : X) = u := by simpa only [mem_fixed, Function.iterate_one] using u.property
  apply Subtype.ext
  change sigma (sigma (u : X)) = u
  rw [hu, hu]

section Population
variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L] [CharP L 2]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (r : ℕ) (hr : 0 < r) (hodd : Odd r)
  [Fintype (fixed (pointEnd L sigma) r)] [Nontrivial (fixed (pointEnd L sigma) r)]
  (A : G2OriginalIsolatedOddR29.FieldRecognition
    ((automorphism (pointEnd L sigma) r hr) ^ 2) r)
  (unipotent : Irr (fixed (pointEnd L sigma) r) → Prop)
  (T : TableData ((automorphism (pointEnd L sigma) r hr) ^ 2) unipotent)
  (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)

/-- Raw data exists at exactly the two printed cubic rows, not all labels. -/
def CubicData := ∀ j : Fin 2,
  RawCubicContext F L G sigma r hr hodd A (T.row (cubicIndex j))
    (cubic_field T j) (T.invariant (cubicIndex j)) zeta hzeta (T.phase j) (T.phase_valid j)

theorem row_relation
    (u : fixed (pointEnd L sigma) 1) (hu : orderOf u = 4)
    (D : CubicData F L G sigma r hr hodd A unipotent T zeta hzeta)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) (i : Fin 21) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      (T.row i).realization (characterStabilizer (T.row i))) := by
  by_cases hc : rowKind i = .cubic
  · obtain ⟨j, rfl⟩ := cubic_index_of_kind i hc
    exact from_rawCubicContext F L G sigma r hr hodd A (T.row (cubicIndex j))
      (cubic_field T j) (T.invariant (cubicIndex j)) zeta hzeta
      (T.phase j) (T.phase_valid j) (D j) hB
  · have hf : (T.row i).field = ⊥ ∨ (T.row i).field = cyclotomicField 4 := by
      rw [T.field i, rowField]
      cases h : rowKind i <;> simp_all
    obtain ⟨P, _⟩ := ReeEasyOriginalR37.original_realization
      ((automorphism (pointEnd L sigma) r hr) ^ 2) r hodd A
      (fixedElement (pointEnd L sigma) r u) ((fixedElement_order _ _ _).trans hu)
      (fixedElement_invariant _ _ _ _) (T.row i) (T.invariant i) hf (hB _)
    exact ⟨P⟩

/-- The actual table label is recovered from the prescribed unipotent chi;
the very same realization is retained. Nonidentity series are separate. -/
theorem original_unipotent_relation
    (u : fixed (pointEnd L sigma) 1) (hu : orderOf u = 4)
    (D : CubicData F L G sigma r hr hodd A unipotent T zeta hzeta)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : unipotent chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  obtain ⟨i, rfl⟩ := T.exhaustive chi hchi
  exact row_relation F L G sigma r hr hodd A unipotent T zeta hzeta u hu D hB i

end Population
end Feit.ReeFin21PopulationR55
