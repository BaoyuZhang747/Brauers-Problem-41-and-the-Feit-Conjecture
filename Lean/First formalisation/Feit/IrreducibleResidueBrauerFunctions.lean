import Feit.ResidueBrauerIndependence
import Feit.SimpleClassAutomorphisms

/-! Actual irreducible Brauer characters as a finite subtype of regular
functions. The simple-class correspondence is proved from genuine Brauer
independence, and automorphisms act by literal inverse pullback of functions.
No character-label identification or stability input is postulated. -/

noncomputable section
namespace Feit.ResidueBrauerCharacter

open SimpleRepresentationClasses

universe u
variable {p : ℕ} {O E K G : Type u}
  [CommRing O] [Field E] [Field K] [Algebra O E] [Algebra O K]
  [Group G] [Finite G]

/-- Literal functions afforded by the actual simple modular classes, in
the characteristic-zero, algebraically closed residue setting. -/
def IrreducibleBrauerFunction [IsAlgClosed E] [CharP E p] [CharZero K]
    (_hp : p.Prime) (r : CompatibleResidueRootLift O E (primeRegularExponent p G)) :=
  {f : PrimeRegularElement (G := G) p → K //
    f ∈ Set.range (fun c : Class E G => character (K := K) r (representation E G c))}

variable [IsAlgClosed E] [CharP E p] [CharZero K]
  (hp : p.Prime) (r : CompatibleResidueRootLift O E (primeRegularExponent p G))

def ofClass (c : Class E G) : IrreducibleBrauerFunction (K := K) hp r :=
  ⟨character r (representation E G c), ⟨c, rfl⟩⟩

theorem ofClass_surjective : Function.Surjective (ofClass (K := K) hp r) := by
  rintro ⟨f, c, hc⟩
  exact ⟨c, Subtype.ext hc⟩

theorem ofClass_injective (hinj : Function.Injective (algebraMap O K)) :
    Function.Injective (ofClass (K := K) hp r) := by
  intro c d h
  exact (simpleCharacters_linearIndependent hp r hinj).injective (congrArg Subtype.val h)

def classEquiv (hinj : Function.Injective (algebraMap O K)) :
    Class E G ≃ IrreducibleBrauerFunction (K := K) hp r :=
  Equiv.ofBijective (ofClass hp r) ⟨ofClass_injective hp r hinj, ofClass_surjective hp r⟩

instance : Finite (IrreducibleBrauerFunction (K := K) hp r) :=
  Finite.of_surjective (ofClass hp r) (ofClass_surjective hp r)

instance : Fintype (IrreducibleBrauerFunction (K := K) hp r) := Fintype.ofFinite _

/-- The conventional left action on regular functions uses inverse pullback. -/
def pullFunction (φ : MulAut G) (f : PrimeRegularElement (G := G) p → K) :
    PrimeRegularElement (G := G) p → K :=
  fun g => f ⟨φ.symm g.val, g.property.map φ.symm.toMonoidHom⟩

omit [IsAlgClosed E] [CharP E p] [CharZero K] in
theorem character_automorphism (φ : MulAut G) (c : Class E G) :
    character (K := K) r (representation E G (automorphism φ c)) =
      pullFunction φ (character r (representation E G c)) := by
  rw [character_equiv r (automorphismEquiv φ c)]
  rfl

/-- Closure under literal function pullback is proved by the actual
representation automorphism equivalence. -/
def pullBrauer (φ : MulAut G) (χ : IrreducibleBrauerFunction (K := K) hp r) :
    IrreducibleBrauerFunction (K := K) hp r :=
  ⟨pullFunction φ χ.val, by
    obtain ⟨c, hc⟩ := χ.property
    exact ⟨automorphism φ c, (character_automorphism r φ c).trans
      (congrArg (pullFunction φ) hc)⟩⟩

@[simp] theorem ofClass_automorphism (φ : MulAut G) (c : Class E G) :
    ofClass (K := K) hp r (automorphism φ c) = pullBrauer hp r φ (ofClass hp r c) :=
  Subtype.ext (character_automorphism r φ c)

instance : MulAction (MulAut G) (IrreducibleBrauerFunction (K := K) hp r) where
  smul := pullBrauer hp r
  one_smul χ := by apply Subtype.ext; rfl
  mul_smul φ ψ χ := by apply Subtype.ext; rfl

@[simp] theorem smul_apply (φ : MulAut G)
    (χ : IrreducibleBrauerFunction (K := K) hp r) (g : PrimeRegularElement (G := G) p) :
    (φ • χ).val g = χ.val ⟨φ.symm g.val, g.property.map φ.symm.toMonoidHom⟩ := rfl

/-- The class subset attached to a literal set of irreducible Brauer functions. -/
def classesOf (S : Set (IrreducibleBrauerFunction (K := K) hp r)) : Set (Class E G) :=
  (ofClass hp r) ⁻¹' S

theorem classesOf_stable {P : Type*} [Group P] (a : P →* MulAut G)
    (S : Set (IrreducibleBrauerFunction (K := K) hp r))
    (hS : ∀ g : P, ∀ χ ∈ S, (a g) • χ ∈ S) :
    ∀ g : P, ∀ c ∈ classesOf hp r S, automorphism (a g) c ∈ classesOf hp r S := by
  intro g c hc
  change ofClass hp r (automorphism (a g) c) ∈ S
  rw [ofClass_automorphism]
  exact hS g (ofClass hp r c) hc

/-- Fixed simple classes correspond exactly to fixed actual functions. -/
theorem ofClass_fixed_iff (hinj : Function.Injective (algebraMap O K))
    (φ : MulAut G) (c : Class E G) :
    φ • ofClass (K := K) hp r c = ofClass hp r c ↔ automorphism φ c = c := by
  change pullBrauer hp r φ (ofClass hp r c) = ofClass hp r c ↔ automorphism φ c = c
  rw [← ofClass_automorphism]
  exact (ofClass_injective hp r hinj).eq_iff

end Feit.ResidueBrauerCharacter
