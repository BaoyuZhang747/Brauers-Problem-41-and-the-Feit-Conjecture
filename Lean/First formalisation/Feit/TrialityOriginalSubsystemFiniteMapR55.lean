import Feit.FiniteFieldSpecialLinearDescent
import Feit.TrialityOriginalRootGroupFixationR55

/-! The original finite subsystem map downstream of an actual algebraic
subsystem realization. The algebraic SL3 realization, its root-model
interpretation and standard root generation remain precise structural
application data. The finite embedding and its field covariance are
constructed here; they are not input fields. Scalar and matrix descent
reuse the retained finiteSpecialLinearMap without rebuilding them. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalSubsystemFiniteMapR55
open scoped MatrixGroups
open E7CoordinateLattice

variable (k : Type*) [Field k] [Fintype k]
variable {G : Type*} [Group G]

def subsystem (x : Fin 6 → AlgebraicClosure k → G) : Subgroup G :=
  Subgroup.closure (Set.range (fun z : Fin 6 × AlgebraicClosure k => x z.1 z.2))

variable (x : Fin 6 → AlgebraicClosure k → G)
  (e : SL(3, AlgebraicClosure k) ≃* subsystem k x)

def algebraicHom : SL(3, AlgebraicClosure k) →* G :=
  (subsystem k x).subtype.comp e.toMonoidHom

/-- Root-parameter covariance extends to the same whole algebraic subsystem. -/
theorem original_generated_covariance {I : Type*}
    (gen : I → SL(3, AlgebraicClosure k))
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (A : G →* G) (B : SL(3, AlgebraicClosure k) →* SL(3, AlgebraicClosure k))
    (hparam : ∀ i, A (algebraicHom k x e (gen i)) =
      algebraicHom k x e (B (gen i))) :
    ∀ M, A (algebraicHom k x e M) = algebraicHom k x e (B M) := by
  let left := A.comp (algebraicHom k x e)
  let right := (algebraicHom k x e).comp B
  have hle : Subgroup.closure (Set.range gen) ≤ left.eqLocus right := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨i, rfl⟩
    exact hparam i
  intro M
  apply hle
  rw [hgen]
  exact Subgroup.mem_top M

def coefficientHom : SL(3, k) →* SL(3, AlgebraicClosure k) :=
  (CentralQuotientFixedObstruction.sourceFixed
    (specialLinearClosureFrobenius k (Fin 3))).subtype.comp
      (finiteSpecialLinearMap k (Fin 3))

@[simp] theorem coefficientHom_apply (M : SL(3, k)) :
    coefficientHom k M =
      Matrix.SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) M := rfl

theorem coefficientHom_injective : Function.Injective (coefficientHom k) := by
  intro M N h
  apply finiteSpecialLinearMap_injective k (Fin 3)
  exact Subtype.ext h

theorem coefficientHom_fixed (M : SL(3, k)) :
    specialLinearClosureFrobenius k (Fin 3) (coefficientHom k M) =
      coefficientHom k M :=
  (finiteSpecialLinearMap k (Fin 3) M).property

variable {I : Type*} (gen : I → SL(3, AlgebraicClosure k))
  (hgen : Subgroup.closure (Set.range gen) = ⊤)
  (tau : MulAut G) (hthree : tau ^ 3 = 1)
  (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
  (F Fq : G →* G) (hF : ∀ g, F g = tau (Fq g))
  (hqparam : ∀ i, Fq (algebraicHom k x e (gen i)) =
    algebraicHom k x e (specialLinearClosureFrobenius k (Fin 3) (gen i)))

/-- Restrict the actual algebraic subsystem map to the finite fixed group. -/
def original_finite_map : SL(3, k) →* SkewFixedPoints.fixedSubgroup F :=
  ((algebraicHom k x e).comp (coefficientHom k)).codRestrict _ (by
    intro M
    change F (algebraicHom k x e (coefficientHom k M)) =
      algebraicHom k x e (coefficientHom k M)
    rw [hF, original_generated_covariance k x e gen hgen Fq
      (specialLinearClosureFrobenius k (Fin 3)) hqparam, coefficientHom_fixed]
    exact TrialityOriginalRootGroupFixationR55.original_subsystem_fixed
      tau hthree x hsign _ (e (coefficientHom k M)).property)

@[simp] theorem original_finite_map_val (M : SL(3, k)) :
    (original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam M).val =
      algebraicHom k x e (coefficientHom k M) := rfl

theorem original_finite_map_injective : Function.Injective
    (original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam) := by
  intro M N h
  apply coefficientHom_injective k
  apply e.injective
  apply Subtype.ext
  exact congrArg (fun z : SkewFixedPoints.fixedSubgroup F => z.val) h

/-- The same prime-field diagram gives the literal finite coefficient covariance. -/
theorem original_coefficient_naturality
    (sigmak : k →+* k) (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
    (hscalar : ∀ a, sigma (algebraMap k (AlgebraicClosure k) a) =
      algebraMap k (AlgebraicClosure k) (sigmak a)) (M : SL(3, k)) :
    Matrix.SpecialLinearGroup.map sigma (coefficientHom k M) =
      coefficientHom k (Matrix.SpecialLinearGroup.map sigmak M) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact hscalar (M i j)

/-- The constructed finite map commutes with the actual restricted field action. -/
theorem original_finite_map_field_covariance
    (Fp : G →* G) (hcomm : Function.Commute F Fp)
    (sigmak : k →+* k) (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
    (hscalar : ∀ a, sigma (algebraMap k (AlgebraicClosure k) a) =
      algebraMap k (AlgebraicClosure k) (sigmak a))
    (hpparam : ∀ i, Fp (algebraicHom k x e (gen i)) =
      algebraicHom k x e (Matrix.SpecialLinearGroup.map sigma (gen i)))
    (M : SL(3, k)) :
    CommutingFixedRestrictionR12.restriction F Fp hcomm
      (original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam M) =
    original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
      (Matrix.SpecialLinearGroup.map sigmak M) := by
  apply Subtype.ext
  change Fp (algebraicHom k x e (coefficientHom k M)) =
    algebraicHom k x e (coefficientHom k (Matrix.SpecialLinearGroup.map sigmak M))
  rw [original_generated_covariance k x e gen hgen Fp
    (Matrix.SpecialLinearGroup.map sigma) hpparam,
    original_coefficient_naturality k sigmak sigma hscalar M]

end Feit.TrialityOriginalSubsystemFiniteMapR55
