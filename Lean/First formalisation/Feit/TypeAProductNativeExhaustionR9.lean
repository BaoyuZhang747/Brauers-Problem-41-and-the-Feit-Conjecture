import Feit.TypeAProductNativeMatrixR9
import Feit.TypeAProductPointExhaustionR9

/-! The SAME-psi native cokernel parametrizes all actual diagonal PGL tuples
fixed by the literal signed matrix word. For successor this is the actual
LEFT word. This is exhaustion of this fixed diagonal torus only; it does
not identify arbitrary stable tori, published characters or old source data. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductNativeExhaustionR9
open Matrix TypeAProductLatticePointsR9 TypeAProductTorusR8
open TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8
open TypeAProjectiveTorusWordR9 TypeAProductNativeMatrixR9
open CycleFactorReversalR9 TypeAProjectiveDualWordR9
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable (v : Equiv.Perm J) (e : J→Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
variable (L : Type*) [Field L] [IsAlgClosed L] [CharP L p]
variable (psi : SourceFiniteFieldConventionR5.Convention L p)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b

theorem matrixPoint_diagonal (i₀ : I) (x : Cokernel J I v e p k b) (j : J) :
    matrixPoint J I v e p k hk b L psi i₀ x j∈diagonalSubgroup I L :=
  ⟨point J I v e p k hk b L psi i₀ x j,rfl⟩

theorem matrixPoint_exhaustive (i₀ : I) (z : J→ProjGenLinGroup I L)
    (hz : ∀j,z j∈diagonalSubgroup I L)
    (hfix : matrixWord L p J I v (fun j=>(e j).symm) (fun _=>b) (fun _=>k) z=z) :
    ∃x,matrixPoint J I v e p k hk b L psi i₀ x=z := by
  obtain ⟨t,ht⟩ := (productEmbedding_range I L J z).mpr hz
  have htfix : projectivePointMap J I Lˣ v e (fun _=>q) i₀ t=t := by
    apply productEmbedding_injective I L J
    have hs := product_torus_square L p J I v (fun j=>(e j).symm)
      (fun _=>b) (fun _=>k) i₀ t
    simp only [Equiv.symm_symm,signedPower_eq] at hs
    rw [ht,hfix] at hs
    exact hs.trans ht.symm
  obtain ⟨x,hx⟩ := TypeAProductPointExhaustionR9.point_exhaustive
    J I v e p k hk b L psi i₀ t htfix
  refine ⟨x,?_⟩
  change productEmbedding I L J (point J I v e p k hk b L psi i₀ x)=z
  rw [hx,ht]

def matrixFixedEquiv (i₀ : I) : Cokernel J I v e p k b ≃
    {z : J→ProjGenLinGroup I L // (∀j,z j∈diagonalSubgroup I L) ∧
      matrixWord L p J I v (fun j=>(e j).symm) (fun _=>b) (fun _=>k) z=z} :=
  Equiv.ofBijective
    (fun x=>⟨matrixPoint J I v e p k hk b L psi i₀ x,
      matrixPoint_diagonal J I v e p k hk b L psi i₀ x,
      matrixPoint_fixed J I v e p k hk b L psi i₀ x⟩)
    ⟨fun _ _ h=>matrixPoint_injective J I v e p k hk b L psi i₀ (congrArg Subtype.val h),by
      intro z
      obtain ⟨x,hx⟩ := matrixPoint_exhaustive J I v e p k hk b L psi i₀ z.val z.property.1 z.property.2
      exact ⟨x,Subtype.ext hx⟩⟩

section Left
variable (r : ℕ) (a : Index r→Equiv.Perm I)

theorem leftPoint_exhaustive (i₀ : I)
    (z : LangFixedTransporterR3.fixedSubgroup
      (leftAut r (ProjGenLinGroup I L) (leftArrows I p k b L r a)))
    (hz : ∀j,z.val j∈diagonalSubgroup I L) :
    ∃x,leftPoint I p k hk b L psi r a i₀ x=z := by
  obtain ⟨x,hx⟩ := matrixPoint_exhaustive (Index r) I (successor r) a
    p k hk b L psi i₀ z.val hz z.property
  exact ⟨x,Subtype.ext hx⟩

end Left
end Feit.TypeAProductNativeExhaustionR9
