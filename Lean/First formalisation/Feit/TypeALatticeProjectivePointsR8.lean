import Feit.TypeARationalDiagonalR8
import Feit.RationalLatticeSourcePointsR8
import Feit.TypeAProjectiveDiagonalEmbeddingR8

/-! Actual projective diagonal points constructed from the genuine type-A
difference cokernel and the SAME source convention. Their opposite-lattice
fixed equation follows from the native quotient relation. No exhaustivity,
perfectness of the finite pairing or rational-series statement is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticeProjectivePointsR8
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeADiagonalPeriodR8
open TypeADiagonalTorusRepresentationR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : Equiv.Perm I) (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)

local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "f" => TypeADiagonalPeriodR8.characterEnd I e q
local notation "g" => TypeADiagonalPeriodR8.cocharacterEnd I e q

abbrev Cokernel := Character I ⧸ (f-1).range

def characterValue : Cokernel I e p k b→+Cocharacter I→+Additive Lˣ :=
  RationalLatticeSourcePointsR8.points (Character I) (Cocharacter I) (pairing I)
    f g (orderOf e) (q^(orderOf e))
    (TypeARationalDiagonalR8.scalar_ne_one I e p k hk b)
    (character_order_period I e q) (pairing_adjoint I e q) L p psi
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

theorem characterValue_fixed (x : Cokernel I e p k b) (y : Cocharacter I) :
    characterValue I e p k hk b L psi x (g y)=
      characterValue I e p k hk b L psi x y :=
  RationalLatticeSourcePointsR8.points_fixed (Character I) (Cocharacter I) (pairing I)
    f g (orderOf e) (q^(orderOf e))
    (TypeARationalDiagonalR8.scalar_ne_one I e p k hk b)
    (character_order_period I e q) (pairing_adjoint I e q) L p psi
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b) x y

theorem characterValue_mk (x : Character I) (y : Cocharacter I) :
    (psi (Additive.toMul (characterValue I e p k hk b L psi
      (QuotientAddGroup.mk' (f-1).range x) y))).val=
      SignedComplexRootsR4.root (q^(orderOf e)-1)^
        (pairing I (RationalLatticeDenominatorR8.numerator (Character I) f (orderOf e) x) y) :=
  RationalLatticeSourcePointsR8.points_mk_psi (Character I) (Cocharacter I) (pairing I)
    f g (orderOf e) (q^(orderOf e))
    (TypeARationalDiagonalR8.scalar_ne_one I e p k hk b)
    (character_order_period I e q) (pairing_adjoint I e q) L p psi
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b) x y

def torusPoint (i₀ : I) (x : Cokernel I e p k b) : ProjectiveDiagonal I Lˣ :=
  (projectivePointsEquiv I Lˣ i₀).symm
    (Multiplicative.ofAdd (characterValue I e p k hk b L psi x))

theorem torusPoint_evaluation (i₀ : I) (x : Cokernel I e p k b) :
    projectiveEvaluation I Lˣ (torusPoint I e p k hk b L psi i₀ x)=
      Multiplicative.ofAdd (characterValue I e p k hk b L psi x) :=
  (projectivePointsEquiv I Lˣ i₀).apply_symm_apply _

theorem torusPoint_zero (i₀ : I) : torusPoint I e p k hk b L psi i₀ 0=1 := by
  apply projectiveEvaluation_injective I Lˣ i₀
  simp only [torusPoint_evaluation,map_one,map_zero]
  rfl

theorem torusPoint_add (i₀ : I) (x z : Cokernel I e p k b) :
    torusPoint I e p k hk b L psi i₀ (x+z)=
      torusPoint I e p k hk b L psi i₀ x*torusPoint I e p k hk b L psi i₀ z := by
  apply projectiveEvaluation_injective I Lˣ i₀
  simp only [map_mul,torusPoint_evaluation,map_add]
  rfl

/-- Literal forward signed power on the per-factor common-scalar quotient. -/
def torusWord (i₀ : I) (t : ProjectiveDiagonal I Lˣ) : ProjectiveDiagonal I Lˣ :=
  (projectivePointsEquiv I Lˣ i₀).symm
    (Multiplicative.ofAdd ((projectiveEvaluation I Lˣ t).toAdd.comp g))

theorem torusWord_representative (i₀ : I) (t : I→Lˣ) :
    torusWord I e p k b L i₀ (QuotientGroup.mk' (commonScalar I Lˣ).range t)=
      QuotientGroup.mk' (commonScalar I Lˣ).range (fun i=>t (e i)^q) := by
  apply (projectivePointsEquiv I Lˣ i₀).injective
  change (projectivePointsEquiv I Lˣ i₀)
    ((projectivePointsEquiv I Lˣ i₀).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro y
  exact (projective_evaluation I e q Lˣ t y).symm

theorem torusPoint_fixed (i₀ : I) (x : Cokernel I e p k b) :
    torusWord I e p k b L i₀ (torusPoint I e p k hk b L psi i₀ x)=
      torusPoint I e p k hk b L psi i₀ x := by
  apply projectiveEvaluation_injective I Lˣ i₀
  change (projectivePointsEquiv I Lˣ i₀)
    ((projectivePointsEquiv I Lˣ i₀).symm _) =
      projectiveEvaluation I Lˣ (torusPoint I e p k hk b L psi i₀ x)
  rw [MulEquiv.apply_symm_apply,torusPoint_evaluation]
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro y
  exact characterValue_fixed I e p k hk b L psi x y

def projectivePoint (i₀ : I) (x : Cokernel I e p k b) :
    Matrix.ProjGenLinGroup I L :=
  TypeAProjectiveDiagonalEmbeddingR8.embedding I L (torusPoint I e p k hk b L psi i₀ x)

theorem projectivePoint_mem (i₀ : I) (x : Cokernel I e p k b) :
    projectivePoint I e p k hk b L psi i₀ x∈
      TypeAProjectiveDiagonalEmbeddingR8.diagonalSubgroup I L :=
  ⟨torusPoint I e p k hk b L psi i₀ x,rfl⟩

end Feit.TypeALatticeProjectivePointsR8
