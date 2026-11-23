import Feit.SimpleClassGroupEquiv
import Feit.SimpleClassesAboveAutomorphisms
import Feit.NormalRestrictionAutomorphism
import Feit.ComplementSimpleClassInertia

/-! The second fixed simple class in the cyclic-overgroup detector argument.
All actions come from actual ambient conjugation, and invariance of the
restricted module comes from one genuine ambient representation. The first
coefficient is the actual composition weight on the original normal subgroup.
No class-family, action, restriction-sum or coefficient-invariance input is
introduced. This is the group/representation step in two_prime_extensions.tex
lines 60--77 and abelian_two_detector.tex lines 58--76; the initial basic-set
coefficient and the later inertia contradiction are separate steps. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation

universe u
variable {K A M P : Type u} [Field K] [IsAlgClosed K] [Group A] [Finite A]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Group P]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)

/-- The same simple module on the literal copy of N inside B. -/
def subgroupOfSimpleRepresentation (c : Class K N) :
    Representation K (N.subgroupOf B) (Carrier K N c) :=
  groupEquivPull (Subgroup.subgroupOfEquivOfLe hNB) (representation K N c)

instance subgroupOfSimpleRepresentation_irreducible (c : Class K N) :
    IsIrreducible (subgroupOfSimpleRepresentation N B hNB c) :=
  (isIrreducible_comp_iff_of_surjective (representation K N c)
    (Subgroup.subgroupOfEquivOfLe hNB).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hNB).surjective).mpr inferInstance

/-- Actual ambient conjugation transported only across subgroup coordinates. -/
def subgroupOfConjugation : A →* MulAut (N.subgroupOf B) :=
  (MulAut.congr (Subgroup.subgroupOfEquivOfLe hNB).symm).toMonoidHom.comp
    (MulAut.conjNormal : A →* MulAut N)

omit [Finite A] in
theorem subgroupOfConjugation_compatible (a : A) (n : N.subgroupOf B) :
    (MulAut.conjNormal a : MulAut B).symm (n : B) =
      ((subgroupOfConjugation N B hNB a).symm n : B) := by
  apply Subtype.ext
  rfl

/-- Fixedness of the actual simple class supplies its representation
equivalence; no separate invariance witness is assumed. -/
def subgroupOfSimpleRepresentation_pullEquiv (c : Class K N) (a : A)
    (hfix : automorphism (MulAut.conjNormal a) c = c) :
    Equiv (pull (subgroupOfConjugation N B hNB a)
      (subgroupOfSimpleRepresentation N B hNB c))
      (subgroupOfSimpleRepresentation N B hNB c) := by
  let e := ((automorphism_eq_self_iff (MulAut.conjNormal a) c).mp hfix).some
  refine { toLinearEquiv := e.toLinearEquiv, isIntertwining' := ?_ }
  intro n
  exact e.isIntertwining' (Subgroup.subgroupOfEquivOfLe hNB n)

omit [IsAlgClosed K] [N.Normal] [B.Normal] in
/-- The actual cyclic restriction coefficient is the original N-weight. -/
theorem coefficient_subgroupOf_eq_weight (R : Representation K A M) (c : Class K N) :
    ModularCoefficientHom.coefficient (N.subgroupOf B)
      (subgroupOfSimpleRepresentation N B hNB c) (R.comp B.subtype) =
      compositionWeight (R.comp N.subtype) c := by
  rw [compositionWeight_eq_repMultiplicity]
  exact (multiplicity_comp_groupEquiv (Subgroup.subgroupOfEquivOfLe hNB)
    (representation K N c) (R.comp N.subtype)).symm

variable [IsCyclic (B ⧸ N.subgroupOf B)]

/-- A prime-to-p coefficient at an actual conjugation-fixed N-class yields
an actual conjugation-fixed B-class above it, for the same ambient module. -/
theorem exists_fixed_above_ambient_restriction {p : ℕ} [Fact p.Prime]
    (ι : P →* A) (hP : IsPGroup p P) (R : Representation K A M)
    (c : Class K N)
    (hfix : ∀ g : P, automorphism (MulAut.conjNormal (ι g)) c = c)
    (hn : ¬ p ∣ compositionWeight (R.comp N.subtype) c) :
    ∃ d : Class K B,
      IsAbove (N.subgroupOf B) (subgroupOfSimpleRepresentation N B hNB c) d ∧
      (∀ g : P, automorphism (MulAut.conjNormal (ι g)) d = d) ∧
      ¬ p ∣ ModularCoefficientHom.coefficient B (representation K B d) R := by
  let φ : P →* MulAut B := (MulAut.conjNormal : A →* MulAut B).comp ι
  let ψ : P →* MulAut (N.subgroupOf B) := (subgroupOfConjugation N B hNB).comp ι
  obtain ⟨d, hd, hn'⟩ := exists_fixed_above_coefficient (N.subgroupOf B)
    (subgroupOfSimpleRepresentation N B hNB c) φ ψ
    (fun g n => subgroupOfConjugation_compatible N B hNB (ι g) n)
    (fun g => subgroupOfSimpleRepresentation_pullEquiv N B hNB c (ι g) (hfix g))
    hP (R.comp B.subtype) (fun g => restrictionPullEquiv B R (ι g))
    (by rwa [coefficient_subgroupOf_eq_weight N B hNB R c])
  refine ⟨d.val, d.property, hd, ?_⟩
  rw [compositionWeight_eq_repMultiplicity] at hn'
  exact hn'

set_option backward.isDefEq.respectTransparency false in
/-- In the two-prime detector the acting p-group is the actual Sylow
subgroup of the complement, rather than a Sylow subgroup of A. -/
theorem exists_fixed_above_complement_sylow {p : ℕ} [Fact p.Prime]
    (H : Subgroup A) (S : Sylow p H) (R : Representation K A M)
    (c : Class K N)
    (hfix : ∀ g : S, automorphism (MulAut.conjNormal ((g : H) : A)) c = c)
    (hn : ¬ p ∣ compositionWeight (R.comp N.subtype) c) :
    ∃ d : Class K B,
      IsAbove (N.subgroupOf B) (subgroupOfSimpleRepresentation N B hNB c) d ∧
      (∀ g : S, automorphism (MulAut.conjNormal ((g : H) : A)) d = d) ∧
      ¬ p ∣ ModularCoefficientHom.coefficient B (representation K B d) R :=
  exists_fixed_above_ambient_restriction (P := S) N B hNB
    (H.subtype.comp (S : Subgroup H).subtype) S.isPGroup' R c hfix hn

end Feit.SimpleRepresentationClasses
