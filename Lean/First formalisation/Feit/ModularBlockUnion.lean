import Feit.IrreducibleResidueBrauerFunctions
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Idempotents

/-! Actual modular block unions and their genuine Brauer functions.

A block is a literal nonzero primitive central idempotent of the modular
group algebra. Membership of a simple representation means that idempotent
acts as its identity. Stability of the class/function subset is derived from
transport of the actual group-algebra basis, not assumed as a block relation.
No complete block decomposition, basic-set property or detector is postulated.

The primitive-idempotent definition and its ring-equivalence proof are adapted
from ModularRep/PrimitiveCentralIdempotent.lean, with the representation
transport argument from ModularRep/IBrBlockAutomorphism.lean, in the pinned
ModularRep-Lean commit 1623a626227f65670d035dbfa1170f07554ea2a8.
See licenses/ModularRep-APACHE-2.0.txt. Our action is left inverse-pullback,
so the group-algebra basis is transported by the forward automorphism.
-/

noncomputable section
namespace Feit.ModularBlocks

/-- Primitivity is in the actual center of the actual algebra. -/
structure IsPrimitiveCentralIdempotent {A : Type*} [Ring A] (b : A) : Prop where
  idempotent : IsIdempotentElem b
  central : IsMulCentral b
  ne_zero : b ≠ 0
  eq_zero_or_eq_self : ∀ c : A, IsIdempotentElem c → IsMulCentral c → c * b = c →
    c = 0 ∨ c = b

theorem IsPrimitiveCentralIdempotent.mapRingEquiv
    {A B : Type*} [Ring A] [Ring B] {b : A}
    (hb : IsPrimitiveCentralIdempotent b) (f : A ≃+* B) :
    IsPrimitiveCentralIdempotent (f b) where
  idempotent := by
    change f b * f b = f b
    rw [← map_mul, hb.idempotent.eq]
  central := MulEquivClass.apply_mem_center f hb.central
  ne_zero := fun h => hb.ne_zero (f.injective (h.trans f.map_zero.symm))
  eq_zero_or_eq_self := by
    intro c hc hz hcb
    have hi : IsIdempotentElem (f.symm c) := by
      change f.symm c * f.symm c = f.symm c
      rw [← map_mul, hc.eq]
    have hz' : IsMulCentral (f.symm c) := MulEquivClass.apply_mem_center f.symm hz
    have hcb' : f.symm c * b = f.symm c := by
      apply f.injective
      simpa only [map_mul, f.apply_symm_apply] using hcb
    rcases hb.eq_zero_or_eq_self (f.symm c) hi hz' hcb' with h | h
    · left
      simpa only [f.apply_symm_apply, map_zero] using congrArg f h
    · right
      simpa only [f.apply_symm_apply] using congrArg f h

universe u
variable {K G V W : Type u} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Literal blocks of the modular group algebra, with no abstract labels. -/
abbrev Block (K G : Type u) [Field K] [Group G] :=
  {b : MonoidAlgebra K G // IsPrimitiveCentralIdempotent b}

def mapBlock (φ : MulAut G) (b : Block K G) : Block K G :=
  ⟨MonoidAlgebra.mapDomainRingEquiv K φ b.val,
    b.property.mapRingEquiv (MonoidAlgebra.mapDomainRingEquiv K φ)⟩

/-- The actual block idempotent acts as the identity on the actual module. -/
def Supports (b : Block K G) (ρ : Representation K G V) : Prop :=
  ∀ v : ρ.asModule, b.val • v = v

theorem supports_equiv (b : Block K G)
    {ρ : Representation K G V} {τ : Representation K G W}
    (e : Representation.Equiv ρ τ) (h : Supports b ρ) : Supports b τ := by
  intro w
  let f := SimpleRepresentationClasses.moduleEquivOfEquiv e
  obtain ⟨v, rfl⟩ := f.surjective w
  rw [← f.map_smul, h]

theorem pull_asAlgebraHom_map (φ : MulAut G) (ρ : Representation K G V)
    (x : MonoidAlgebra K G) :
    (SimpleRepresentationClasses.pull φ ρ).asAlgebraHom
      (MonoidAlgebra.mapDomainRingEquiv K φ x) = ρ.asAlgebraHom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r =>
      simp [Representation.asAlgebraHom_single, SimpleRepresentationClasses.pull]

theorem supports_pull (φ : MulAut G) (b : Block K G)
    (ρ : Representation K G V) (h : Supports b ρ) :
    Supports (mapBlock φ b) (SimpleRepresentationClasses.pull φ ρ) := by
  intro v
  apply (SimpleRepresentationClasses.pull φ ρ).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul]
  change (SimpleRepresentationClasses.pull φ ρ).asAlgebraHom
    (MonoidAlgebra.mapDomainRingEquiv K φ b.val)
    ((SimpleRepresentationClasses.pull φ ρ).asModuleEquiv v) = _
  rw [pull_asAlgebraHom_map]
  let w : ρ.asModule := ρ.asModuleEquiv.symm
    ((SimpleRepresentationClasses.pull φ ρ).asModuleEquiv v)
  have hw := congrArg ρ.asModuleEquiv (h w)
  simpa only [Representation.asModuleEquiv_map_smul,
    LinearEquiv.apply_symm_apply, w] using hw

variable [Finite G]
open SimpleRepresentationClasses

/-- Actual simple classes belonging to a union of literal blocks. -/
def classes (U : Set (Block K G)) : Set (Class K G) :=
  {c | ∃ b ∈ U, Supports b (representation K G c)}

theorem classes_stable {P : Type*} [Group P] (a : P →* MulAut G)
    (U : Set (Block K G))
    (hU : ∀ g : P, ∀ b ∈ U, mapBlock (a g) b ∈ U) :
    ∀ g : P, ∀ c ∈ classes U, automorphism (a g) c ∈ classes U := by
  rintro g c ⟨b, hb, hc⟩
  exact ⟨mapBlock (a g) b, hU g b hb,
    supports_equiv _ (automorphismEquiv (a g) c).symm
      (supports_pull (a g) b (representation K G c) hc)⟩

end Feit.ModularBlocks

namespace Feit.ModularBlocks
open SimpleRepresentationClasses ResidueBrauerCharacter

universe u
variable {p : ℕ} {O E K G : Type u}
  [CommRing O] [Field E] [Field K] [Algebra O E] [Algebra O K]
  [IsAlgClosed E] [CharP E p] [CharZero K] [Group G] [Finite G]
  (hp : p.Prime) (r : CompatibleResidueRootLift O E (primeRegularExponent p G))

/-- The actual irreducible Brauer functions in a literal modular block union. -/
def brauerFunctions (U : Set (Block E G)) : Set (IrreducibleBrauerFunction (K := K) hp r) :=
  (ofClass hp r) '' classes U

theorem brauerFunctions_stable {P : Type*} [Group P] (a : P →* MulAut G)
    (U : Set (Block E G))
    (hU : ∀ g : P, ∀ b ∈ U, mapBlock (a g) b ∈ U) :
    ∀ g : P, ∀ χ ∈ brauerFunctions (K := K) hp r U, (a g) • χ ∈ brauerFunctions hp r U := by
  rintro g χ ⟨c, hc, rfl⟩
  exact ⟨automorphism (a g) c, classes_stable a U hU g c hc,
    ofClass_automorphism hp r (a g) c⟩

theorem classesOf_brauerFunctions
    (hinj : Function.Injective (algebraMap O K)) (U : Set (Block E G)) :
    classesOf hp r (brauerFunctions (K := K) hp r U) = classes U := by
  ext c
  constructor
  · rintro ⟨d, hd, hdc⟩
    exact (ofClass_injective hp r hinj hdc) ▸ hd
  · intro hc
    exact ⟨c, hc, rfl⟩

end Feit.ModularBlocks
