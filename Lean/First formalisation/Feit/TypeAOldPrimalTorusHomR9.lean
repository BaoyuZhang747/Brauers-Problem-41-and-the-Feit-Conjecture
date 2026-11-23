import Feit.TypeAOldPrimalTorusCoordinatesR9
import Feit.TypeAProjectiveDiagonalEmbeddingR8

/-! The chosen coordinates on the SAME old primal torus form an injective
group homomorphism. Consequently integral characters give actual torus
characters, with the literal monomial value and the SAME source psi. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeAOldPrimalTorusHomR9
open Matrix ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldPrimalTorusCoordinatesR9 TypeAProjectiveDiagonalEmbeddingR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)

def chart : DiagonalSL (Fin D.n) Lˣ→*GeneralLinearGroup (Fin D.n) L :=
  ((MulAut.conj T.primalConjugator).toMonoidHom.comp
    (diagonalHom (Fin D.n) L)).comp (DiagonalSL (Fin D.n) Lˣ).subtype

theorem chart_injective : Function.Injective (chart F L D lower T) := by
  intro u v h
  apply Subtype.ext
  have hd : diagonalHom (Fin D.n) L u.val=diagonalHom (Fin D.n) L v.val :=
    (MulAut.conj T.primalConjugator).injective h
  funext i
  apply Units.ext
  have he := congrArg (fun g : GeneralLinearGroup (Fin D.n) L=>g.val i i) hd
  change Matrix.diagonal (fun j=>(u.val j:L)) i i=
    Matrix.diagonal (fun j=>(v.val j:L)) i i at he
  simpa only [Matrix.diagonal_apply_eq] using he

@[simp] theorem chart_coordinates (t : torusPoints F L D lower T) :
    chart F L D lower T (coordinates F L D lower T t)=t.val.val :=
  (coordinates_value F L D lower T t).symm

def coordinatesHom : torusPoints F L D lower T→*DiagonalSL (Fin D.n) Lˣ where
  toFun := coordinates F L D lower T
  map_one' := by
    apply chart_injective F L D lower T
    rw [chart_coordinates,map_one]
    rfl
  map_mul' t u := by
    apply chart_injective F L D lower T
    rw [map_mul,chart_coordinates,chart_coordinates,chart_coordinates]
    rfl

theorem coordinatesHom_injective : Function.Injective (coordinatesHom F L D lower T) := by
  intro t u h
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg (chart F L D lower T) h
  exact (chart_coordinates F L D lower T t).symm.trans
    (he.trans (chart_coordinates F L D lower T u))

def latticeCharacter (x : Character (Fin D.n)) : torusPoints F L D lower T→*Lˣ where
  toFun t := Additive.toMul (evaluate (Fin D.n) Lˣ (coordinatesHom F L D lower T t) x)
  map_one' := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin D.n)).range x
    rw [map_one]
    change (∏i,(1:Lˣ)^a i)=1
    simp
  map_mul' t u := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin D.n)).range x
    rw [map_mul]
    change (∏i,((coordinatesHom F L D lower T t).val i*
      (coordinatesHom F L D lower T u).val i)^a i)=
      (∏i,(coordinatesHom F L D lower T t).val i^a i)*
        (∏i,(coordinatesHom F L D lower T u).val i^a i)
    simp only [mul_zpow,Finset.prod_mul_distrib]

def complexCharacter (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)
    (x : Character (Fin D.n)) : torusPoints F L D lower T→*ℂˣ :=
  ((PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp psi.toMonoidHom).comp
    (latticeCharacter F L D lower T x)

@[simp] theorem complexCharacter_value (p : ℕ)
    (psi : SourceFiniteFieldConventionR5.Convention L p) (x : Character (Fin D.n))
    (t : torusPoints F L D lower T) :
    complexCharacter F L D lower T p psi x t=
      (psi (Additive.toMul (evaluate (Fin D.n) Lˣ (coordinates F L D lower T t) x))).val := rfl

end Feit.TypeAOldPrimalTorusHomR9
