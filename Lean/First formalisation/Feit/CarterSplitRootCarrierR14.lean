import Mathlib.GroupTheory.Coxeter.Length
import Feit.ImportedLinearAlgebraRootSystemBaseR14
import Feit.ImportedLinearAlgebraRootSystemWeylGroupR14
import Feit.ImportedLinearAlgebraRootSystemIsValuedInR14
import Feit.ImportedLinearAlgebraRootSystemReducedR14
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Feit.ParabolicLeviProjectionR13
import Feit.RadicalAverageTranslationR14
import Feit.Induction
import Feit.CharacterTypes

/-!
WORK ONLY: proposed carrier and proposition signatures, not an approved input.
Not installed, elaborated, compiled, or used. No axiom or theorem is asserted here.
Scope: the manuscript's split finite reductive groups, not all twisted BN-pairs.

Layers are deliberately separate:
* actual subgroup/quotient/root coordinates and their structural BN axioms;
* Carter's additional ordered commutator and coherent-lift hypotheses;
* named propositions for old geometric consequences;
* literal function spaces, cuspidality, constituent degrees, and raw averages.
No normalized gallery, desired D, periodic operator, or generator permutation is data.
-/
noncomputable section
open scoped Classical BigOperators

namespace Feit.CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- The torus is literally B intersect N, as a subgroup of N. -/
structure BNSubgroups (G : Type*) [Group G] where
  B : Subgroup G
  N : Subgroup G
  U : Subgroup G
  torusNormal : (B.subgroupOf N).Normal

namespace BNSubgroups
variable (D : BNSubgroups G)
instance : (D.B.subgroupOf D.N).Normal := D.torusNormal
abbrev W := D.N ⧸ D.B.subgroupOf D.N
def T : Subgroup G := D.B ⊓ D.N
end BNSubgroups

variable (P : RootPairing I ℚ X Y) [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) (D : BNSubgroups G)

/-- Actual root and Coxeter coordinates on the SAME normalizer quotient.
The transporter is a choice of a root's simple-root representative, not a group law.
Its compatibility is explicit. The root family below is derived from D.U.
No arbitrary labelled root subgroups are supplied. -/
structure RootCoordinates where
  matrix : CoxeterMatrix b.support
  coxeter : CoxeterSystem matrix D.W
  rootWeyl : D.W ≃* P.weylGroup
  simple_compat (i : b.support) :
    rootWeyl (coxeter.simple i) = RootPairing.weylGroup.ofIdx P i
  lift : D.W → D.N
  lift_quotient (w : D.W) : QuotientGroup.mk' (D.B.subgroupOf D.N) (lift w) = w
  lift_one : lift 1 = 1
  longest : D.W
  longest_length (w : D.W) : coxeter.length w ≤ coxeter.length longest
  rootTransporter : I → D.W × b.support
  rootTransporter_spec (a : I) :
    P.weylGroupToPerm (rootWeyl (rootTransporter a).1) (rootTransporter a).2 = a

variable {P b D}
namespace RootCoordinates
variable (C : RootCoordinates P b D)
def act (w : D.W) : Equiv.Perm I := P.weylGroupToPerm (C.rootWeyl w)
def representative (w : D.W) : G := C.lift w
def conjugate (_C : RootCoordinates P b D) (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom
/-- Carter x^n = n^-1*x*n: keep this convention separate from conjugate. -/
def rightConjugate (H : Subgroup G) (n : G) : Subgroup G := C.conjugate n⁻¹ H
def negativeU : Subgroup G := C.rightConjugate D.U (C.representative C.longest)
def simpleRootGroup (i : b.support) : Subgroup G :=
  D.U ⊓ C.rightConjugate C.negativeU (C.representative (C.coxeter.simple i))
/-- For a=w(simple_i), transport the derived simple Carter root subgroup by n_w.
Independence of this choice is a separate old geometric consequence below. -/
def rootGroup (a : I) : Subgroup G :=
  C.conjugate (C.representative (C.rootTransporter a).1)
    (C.simpleRootGroup (C.rootTransporter a).2)
/-- Carter's actual inversion subgroup, not a cardinality surrogate. -/
def inversionU (w : D.W) : Subgroup G :=
  D.U ⊓ C.rightConjugate D.U
    (C.representative C.longest * C.representative w)
def rootSpan (_C : RootCoordinates P b D) (J : Finset I) : Submodule ℚ X :=
  Submodule.span ℚ (P.root '' (J : Set I))
def rootsIn (J : Finset I) : Set I := {a | P.root a ∈ C.rootSpan J}
def generatedRoots (A : Set I) : Subgroup G := ⨆ a ∈ A, C.rootGroup a
def levi (J : Finset I) : Subgroup G := D.T ⊔ C.generatedRoots (C.rootsIn J)
def radical (base : P.Base) (J : Finset I) : Subgroup G :=
  C.generatedRoots {a | base.IsPos a ∧ a ∉ C.rootsIn J}
def parabolic (base : P.Base) (J : Finset I) : Subgroup G :=
  C.levi J ⊔ C.radical base J
def reducedU (K : Finset I) (w : D.W) : Subgroup G :=
  C.radical b K ⊓ C.inversionU w⁻¹
def imageSimple (w : D.W) (J : Finset I) : Finset I := J.map (C.act w).toEmbedding
def doubleCoset (_C : RootCoordinates P b D) (n : G) : Set G :=
  {g | ∃ x : D.B, ∃ y : D.B, g = (x : G) * n * (y : G)}
end RootCoordinates

variable (C : RootCoordinates P b D)

/-- Literal BN axioms and the finite split condition (Carter pp42,50).
The quotient and root system are already fixed, not hidden in an arbitrary predicate. -/
structure SplitBNAxioms (p : ℕ) : Prop where
  prime : p.Prime
  generated : D.B ⊔ D.N = ⊤
  U_le_B : D.U ≤ D.B
  U_normal : (D.U.subgroupOf D.B).Normal
  U_pgroup : IsPGroup p D.U
  torus_abelian : ∀ x y : D.T, x * y = y * x
  torus_pprime : Nat.Coprime p (Nat.card D.T)
  split_disjoint : D.U ⊓ D.T = ⊥
  split_product : ∀ x : D.B, ∃ u : D.U, ∃ t : D.T, (x : G) = u * t
  core : (⨅ n : D.N, C.conjugate (n : G) D.B) = D.T
  bn_nontrivial (i : b.support) :
    C.conjugate (C.representative (C.coxeter.simple i)) D.B ≠ D.B
  bn_bruhat (i : b.support) (n : D.N) (x : D.B) :
    C.representative (C.coxeter.simple i) * (x : G) * (n : G) ∈
      C.doubleCoset (C.representative (C.coxeter.simple i) * (n : G)) ∪
      C.doubleCoset (n : G)

/-- Separate Chapter10 representative hypothesis, at every reduced expression. -/
def CoherentLifts : Prop := ∀ l : List b.support, C.coxeter.IsReduced l →
  C.representative (C.coxeter.wordProd l) =
    (l.map (fun i => C.representative (C.coxeter.simple i))).prod

/-- Product in the stated order; no subgroup closure is silently substituted. -/
def orderedRootProduct (l : List I) : Set G :=
  {g | ∃ x : Fin l.length → G,
    (∀ k, x k ∈ C.rootGroup (l.get k)) ∧
    g = (List.ofFn x).prod}

/-- Proposed split crystallographic specialization of Carter's separate commutator
hypothesis. The ordered product, not just generated-subgroup containment, is required.
The precise positive coefficient domain and ordering require the source peer. -/
def OrderedCommutators : Prop := ∃ order : LinearOrder I,
  letI := order
  ∀ a a', b.IsPos a → b.IsPos a' → a ≠ a' →
    ∃ l : List I, l.Nodup ∧
      (∀ c ∈ l, a < c ∧ a' < c ∧
        ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ P.root c = r • P.root a + s • P.root a') ∧
      ∀ z ∈ (⁅C.rootGroup a, C.rootGroup a'⁆ : Subgroup G),
        z ∈ orderedRootProduct C l

/-! Old geometric consequence propositions; no proof or input inhabitant below. -/

def RootIdentification : Prop :=
  (∀ w : D.W, ∀ i : b.support,
    C.rootGroup (C.act w i) =
      C.conjugate (C.representative w) (C.simpleRootGroup i)) ∧
  (∀ w : D.W, C.inversionU w =
    C.generatedRoots {a | b.IsPos a ∧ ¬ b.IsPos (C.act w a)})

/-- Reusable semidirect-product geometry. The projection is subsequently constructed. -/
structure LeviSplit (L U : Subgroup G) : Prop where
  normal : (U.subgroupOf (L ⊔ U)).Normal
  disjoint : L ⊓ U = ⊥
  product : ∀ x : ↥(L ⊔ U), ∃ l : L, ∃ u : U, (x : G) = (l : G) * (u : G)

namespace LeviSplit
variable {L U : Subgroup G} (h : LeviSplit L U)
def projection : ↥(L ⊔ U) →* L := by
  letI := h.normal
  exact ParabolicLeviProjectionR13.projection (L ⊔ U) L U
    le_sup_left le_sup_right h.disjoint h.product
end LeviSplit

/-- Actual local rank-one parabolic and radical inside the same larger Levi. -/
def localRadical (base : P.Base) (J K : Finset I) : Subgroup G :=
  C.radical base J ⊓ C.levi K
def localParabolic (base : P.Base) (J K : Finset I) : Subgroup G :=
  C.levi J ⊔ localRadical C base J K

structure LeviGeometry : Prop where
  full (base : P.Base) (J : Finset I) (hJ : J ⊆ base.support) :
    LeviSplit (C.levi J) (C.radical base J)
  local_split (base : P.Base) (J K : Finset I)
    (hJ : J ⊆ K) (hK : K ⊆ base.support) :
    LeviSplit (C.levi J) (localRadical C base J K)
  local_le (base : P.Base) (J K : Finset I)
    (hJ : J ⊆ K) (hK : K ⊆ base.support) :
    localParabolic C base J K ≤ C.levi K

/-- G1: exact old full-to-reduced root geometry, before any averaging equation. -/
def FullToReducedGeometry : Prop :=
  ∀ J K : Finset I, J ⊆ b.support → K ⊆ b.support →
  ∀ w : D.W, C.imageSimple w J = K →
    let A := C.radical b K ⊓ C.inversionU (C.longest * w⁻¹)
    let H := C.reducedU K w
    A ⊓ H = ⊥ ∧ A ≤ C.radical b K ∧ H ≤ C.radical b K ∧
    (∀ u : C.radical b K, ∃ a : A, ∃ h : H, (u : G) = a * h) ∧
    C.conjugate (C.representative w)⁻¹ A ≤ C.radical b J

/-- G2: exact Carter10.2.3 conjugated-first factorization under additive length. -/
def AdditiveRootProduct : Prop :=
  ∀ J K M : Finset I, J ⊆ b.support → K ⊆ b.support → M ⊆ b.support →
  ∀ w v : D.W, C.imageSimple v J = K → C.imageSimple w K = M →
    C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v →
    let A := C.reducedU M w
    let B := C.conjugate (C.representative w) (C.reducedU K v)
    let T := C.reducedU M (w * v)
    B ≤ T ∧ A ≤ T ∧ B ⊓ A = ⊥ ∧
      ∀ t : T, ∃ z : B, ∃ a : A, (t : G) = z * a

/-! Concrete original coefficient representations and actual cuspidal Gamma. -/
variable {d : ℕ}

def Cuspidal (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : Prop :=
  ∀ K : Finset I, K ⊂ J → ∀ v : Fin d → ℂ,
    (∀ u : (C.radical b K).subgroupOf (C.levi J),
      ρ u.val v = v) → v = 0

def inflated (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Representation ℂ (C.parabolic b J) (Fin d → ℂ) :=
  ρ.comp (hgeo.full b J hJ).projection

abbrev inducedSpace (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :=
  Representation.coindV (C.parabolic b J).subtype (inflated C hgeo J hJ ρ)

def localInclusion (base : P.Base) (J K : Finset I) :
    (localParabolic C base J K).subgroupOf (C.levi K) →*
      localParabolic C base J K where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def rankOneCharacter (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : C.levi (insert a J) → ℂ :=
  inducedCharacterFunction ((localParabolic C base J (insert a J)).subgroupOf
    (C.levi (insert a J)))
    (fun x => ρ.character ((hgeo.local_split base J (insert a J)
      (Finset.subset_insert a J) hK).projection
      (localInclusion C base J (insert a J) x)))

def unequalRankOneDegrees (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : Prop :=
  ∃ χ ψ : Irr (C.levi (insert a J)), χ ≠ ψ ∧
    characterInnerProduct (χ : C.levi (insert a J) → ℂ)
      (rankOneCharacter C hgeo base J a hK ρ) ≠ 0 ∧
    characterInnerProduct (ψ : C.levi (insert a J) → ℂ)
      (rankOneCharacter C hgeo base J a hK ρ) ≠ 0 ∧ χ.degree ≠ ψ.degree

/-- Choice of the genuine subsystem-longest elements. The displayed sign condition,
not any transport identity, characterizes each choice. Existence is an old Weyl fact. -/
structure SubsystemLongestChoices where
  value : P.Base → Finset I → D.W
  in_subgroup (base : P.Base) (J : Finset I) (hJ : J ⊆ base.support) :
    value base J ∈ Subgroup.closure {w | ∃ a ∈ J,
      w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)}
  reverses (base : P.Base) (J : Finset I) (hJ : J ⊆ base.support) :
    ∀ a ∈ C.rootsIn J, base.IsPos a → ¬ base.IsPos (C.act (value base J) a)

def wall (longest : SubsystemLongestChoices C) (base : P.Base) (J : Finset I) (a : I) :
    D.W := longest.value base (insert a J) * longest.value base J

def pairStabilizes (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
    (w : D.W) : Prop :=
  C.imageSimple w J = J ∧
  ∃ h : ∀ l : C.levi J,
      (C.representative w)⁻¹ * (l : G) * C.representative w ∈ C.levi J,
    ∀ l : C.levi J,
      ρ.character ⟨(C.representative w)⁻¹ * (l : G) * C.representative w, h l⟩ =
        ρ.character l

/-- Actual Carter Gamma membership using constituent degrees, not a free subset.
Equivalence with p_a != 1 uses the separately sourced rank-one two-constituent fact.
The base existential implements 'J union {a} lies in a simple system'. -/
def Gamma (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : Set I :=
  {a | a ∉ J ∧ ∃ base : P.Base, ∃ hK : insert a J ⊆ base.support,
    (wall C longest base J a) ^ 2 = 1 ∧
    pairStabilizes C J ρ (wall C longest base J a) ∧
    unequalRankOneDegrees C hgeo base J a hK ρ}

/-- Actual relative root vectors live in the quotient by span(J). -/
def relativeRoot (J : Finset I) (a : I) : X ⧸ C.rootSpan J :=
  (C.rootSpan J).mkQ (P.root a)

def relativeGamma (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Set (X ⧸ C.rootSpan J) := relativeRoot C J '' Gamma C hgeo longest J ρ

def positiveRelativeGamma (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Set (X ⧸ C.rootSpan J) :=
  relativeRoot C J '' {a | a ∈ Gamma C hgeo longest J ρ ∧ b.IsPos a}

/-- Literal quotient action of the SAME Weyl element. Span stability must be
derived from w(J)=J; no Gamma invariance or positivity preservation is supplied. -/
def relativeAction (J : Finset I) (w : D.W)
    (h : C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w))
      (C.rootSpan J)) : Module.End ℚ (X ⧸ C.rootSpan J) :=
  (C.rootSpan J).mapQ (C.rootSpan J) (P.weylGroupRootRep (C.rootWeyl w)) h

/-- Full-to-reduced equality is an INTERNAL proof obligation from G1 and inflation.
It is deliberately not a field of the BN carrier or a proposed published input. -/
def FullToReducedIdentity (hgeo : LeviGeometry C) : Prop :=
  ∀ J K : Finset I, ∀ hJ : J ⊆ b.support, K ⊆ b.support →
  ∀ w : D.W, C.imageSimple w J = K →
  ∀ d : ℕ, ∀ ρ : Representation ℂ (C.levi J) (Fin d → ℂ),
  ∀ f : inducedSpace C hgeo J hJ ρ,
    RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b K) (C.representative w) f.val =
      RadicalAverageTranslationR14.theta (K := ℂ) (C.reducedU K w) (C.representative w) f.val

/-- R1: the old local raw reverse-wall corollary. It is stated on original source
coinduced functions. Neither normalized galleries nor whole-induced irreducibility
are hypotheses. Source/geometry approval and a real proof/input remain outstanding. -/
def RawOffGammaReverse (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C) : Prop :=
  ∀ J K : Finset I, ∀ hJ : J ⊆ b.support, K ⊆ b.support →
  ∀ a : I, a ∈ b.support → a ∉ J →
  ∀ d : ℕ, ∀ ρ : Representation ℂ (C.levi J) (Fin d → ℂ),
    Representation.IsIrreducible ρ → Cuspidal C J ρ →
    a ∉ Gamma C hgeo longest J ρ →
    let w := wall C longest b J a
    C.imageSimple w J = K →
    ∀ f : inducedSpace C hgeo J hJ ρ,
      RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b J) (C.representative w)⁻¹
        (RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b K) (C.representative w) f.val) =
      (Nat.card (C.inversionU w) : ℂ)⁻¹ • f.val

/-! Moving-pair and split-field seams. They assert no covariance of Gamma. -/

def conjugateLeviMap (J K : Finset I) (n : G)
    (h : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J) :
    C.levi K →* C.levi J :=
  ((MulAut.conj n⁻¹).toMonoidHom.comp (C.levi K).subtype).codRestrict (C.levi J) h

def transportedRho (J K : Finset I) (n : G)
    (h : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Representation ℂ (C.levi K) (Fin d → ℂ) :=
  ρ.comp (conjugateLeviMap C J K n h)

/-- Another INTERNAL obligation: the full average lands in the literal transported
coinduced space. Existing common-Levi transfer is a building block, not this theorem. -/
def MovingLanding (hgeo : LeviGeometry C) : Prop :=
  ∀ J K : Finset I, ∀ hJ : J ⊆ b.support, ∀ hK : K ⊆ b.support,
  ∀ w : D.W, C.imageSimple w J = K →
  ∀ h : ∀ l : C.levi K, (MulAut.conj (C.representative w)⁻¹) (l : G) ∈ C.levi J,
  ∀ d : ℕ, ∀ ρ : Representation ℂ (C.levi J) (Fin d → ℂ),
  ∀ f : inducedSpace C hgeo J hJ ρ,
    RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b K) (C.representative w) f.val ∈
      Representation.coindV (C.parabolic b K).subtype
        (inflated C hgeo K hK (transportedRho C J K (C.representative w) h ρ))

/-- Optional additional ORIGINAL split-field pinning, absent from the general
BN definition. It identifies each derived root group with this same additive
finite field. No q^length identity or field transport theorem is included. -/
structure SplitFieldPinning (k : Type*) [Field k] [Fintype k] where
  x : I → Multiplicative k →* G
  injective (a : I) : Function.Injective (x a)
  range_eq (a : I) : (x a).range = C.rootGroup a

/-- Exact field-action identification on ORIGINAL points and root parameters.
Its effect on parabolics, cuspidality, rank-one constituents and Gamma is to prove. -/
structure FieldAction {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k) where
  sigma : k ≃+* k
  phi : MulAut G
  fixes_torus : D.T.map phi.toMonoidHom = D.T
  on_root_parameters (a : I) (t : k) :
    phi (pin.x a (Multiplicative.ofAdd t)) =
      pin.x a (Multiplicative.ofAdd (sigma t))
  fixes_representatives (w : D.W) : phi (C.representative w) = C.representative w

/-! Candidate old-fact telescopes. These are definitions of PROPOSITIONS, never
axioms, proofs, or inhabitants of an approved input record. Their source fidelity,
actual Lean elaboration, and pre-use review all remain outstanding. -/

def StructuralDomain (p : ℕ) : Prop :=
  Finite G ∧ Finite I ∧ P.IsCrystallographic ∧ P.IsReduced ∧
    SplitBNAxioms C p ∧ CoherentLifts C ∧ OrderedCommutators C

def RootIdentificationSignature (p : ℕ) : Prop :=
  StructuralDomain C p → RootIdentification C

def LeviGeometrySignature (p : ℕ) : Prop :=
  StructuralDomain C p → LeviGeometry C

def ReducedGeometrySignature (p : ℕ) : Prop :=
  StructuralDomain C p → FullToReducedGeometry C

def AdditiveGeometrySignature (p : ℕ) : Prop :=
  StructuralDomain C p → AdditiveRootProduct C

def RankOneReverseSignature (p : ℕ) : Prop :=
  StructuralDomain C p → ∀ hgeo : LeviGeometry C,
    ∀ longest : SubsystemLongestChoices C, RawOffGammaReverse C hgeo longest

end Feit.CarterSplitRootCarrierR14
