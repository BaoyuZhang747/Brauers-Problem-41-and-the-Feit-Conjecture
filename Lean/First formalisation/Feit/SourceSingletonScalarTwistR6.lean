import Feit.FiniteSourceUniformTranslateR6
import Feit.OrdinaryUniformActualLabelsR6

/-! The k=1 source coset is literally a singleton. Its Frobenius stability
makes the original scalar a degree-one torus element, and twisting by its
inverse moves the actual uniform staircase label to the identity singleton.
This is scalar-label algebra; the full/unipotent character comparison is
a separate polynomial calculation. Source: typea_assembly.tex33--37. -/

noncomputable section
namespace Feit.SourceSingletonScalarTwistR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open FiniteTorusCharacterFourierR3 SourceScalarLabelActionR5

variable {L : Type*} [Field L] (φ : MulAut Lˣ) (lam : Lˣ)

theorem mem_coset_one (x : Lˣ) : x∈coset 1 lam ↔ x=lam := by
  change lam⁻¹*x∈rootsOfUnity 1 L ↔ _
  simp only [mem_rootsOfUnity,pow_one,inv_mul_eq_one,eq_comm]

theorem stable_one_iff : Stable φ 1 lam ↔ φ lam=lam := by
  rw [stable_iff]
  change (lam⁻¹ * φ lam) ^ 1 = 1 ↔ φ lam = lam
  rw [pow_one, inv_mul_eq_one]
  exact eq_comm

theorem identity_stable : Stable φ 1 (1:Lˣ) :=
  (stable_one_iff φ 1).mpr (map_one φ)

def scalar (hstable : Stable φ 1 lam) : fixedTorus φ 1 :=
  ⟨lam,by
    change φ^[1] lam=lam
    simpa only [Function.iterate_one] using (stable_one_iff φ lam).mp hstable⟩

@[simp] theorem scalar_val (hstable : Stable φ 1 lam) : (scalar φ lam hstable).val=lam := rfl

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (hstable : Stable φ 1 lam) (a : ℕ) (ha : 0<a)
  [Finite (fixedTorus φ (rank 1 a).factorial)]

theorem labels_remove_scalar :
    scalarLabelAction F L p ψ φ Q hφ hQ (rank 1 a).factorial
      (Nat.factorial_pos _) (rank 1 a) (scalar φ lam hstable)⁻¹
      (labels φ 1 lam hstable a F p ψ (by simp) ha)=
    labels φ 1 1 (identity_stable φ) a F p ψ (by simp) ha := by
  apply (FiniteSourceUniformTranslateR6.labels_scalar_eq_iff F L p ψ φ Q hφ hQ
    1 (by simp) lam 1 hstable (identity_stable φ) a ha
    (scalar φ lam hstable)⁻¹).mpr
  change coset 1 (lam⁻¹*lam)=coset 1 1
  rw [inv_mul_cancel]

end Feit.SourceSingletonScalarTwistR6
