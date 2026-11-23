import Feit.InvariantProjectiveCocycle
import Feit.FiniteCocycleCoefficients
import Feit.CocycleLinearization
import Feit.CentralizerScalar
import Feit.PerfectCentralDefect

/-! An actual finite cover carrying an invariant irreducible representation of
a perfect normal subgroup. Determinant-normalized intertwiners and Schur's lemma
construct the cocycle. Perfectness makes the normal determinant trivial, so its
values lie in the literal finite group of d-th roots of unity, d=dim(V).
The cover, representation, normal embedding and full centralizer scalar are
constructed here; no cover or representation-extension existence is assumed. -/

noncomputable section
namespace Feit.PerfectInvariantCoverR2

open InvariantCharacterIntertwiners CentralCocycleExtension

variable {A V : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N : Subgroup A) [N.Normal] [Group.IsPerfect N]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
  (hinv : ∀ a : A, ∀ n : N,
    ρ.character (conjugationAction N a n) = ρ.character n)

omit [Finite A] [FiniteDimensional ℂ V] [Nontrivial V] [N.Normal]
  [Representation.IsIrreducible ρ] in
theorem normal_determinant_one (n : N) : determinant (ρ.asGroupHom n) = 1 :=
  perfect_hom_to_abelian_eq_one (determinant.comp ρ.asGroupHom) n

theorem projective_determinant_one (a : A) :
    determinant (projective N ρ hinv a) = 1 := by
  rw [projective_determinant, normal_determinant_one N ρ]

theorem factor_pow_dimension_one (q r : A ⧸ N) :
    factor N ρ hinv q r ^ Module.finrank ℂ V = 1 := by
  rw [factor_pow_dimension, projective_determinant_one N ρ hinv, inv_one]

abbrev Coefficients (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  rootsOfUnity (Module.finrank ℂ V) ℂ

instance coefficientsFinite : Finite (Coefficients V) := by
  let : NeZero (Module.finrank ℂ V) := ⟨Module.finrank_pos.ne'⟩
  infer_instance

/-- The actual derived factor restricted to the finite group μ_d. -/
def cocycle : NormalizedCentralCocycle (A ⧸ N) (Coefficients V) :=
  FiniteCocycleCoefficients.restrict (factorCocycle N ρ hinv) (Module.finrank ℂ V)
    (fun q r => (mem_rootsOfUnity _ _).mpr (factor_pow_dimension_one N ρ hinv q r))

@[simp] theorem cocycle_coe (q r : A ⧸ N) :
    (cocycle N ρ hinv q r : ℂˣ) = factor N ρ hinv q r := rfl

abbrev Cover := Extension N (cocycle N ρ hinv)

instance coverFinite : Finite (Cover N ρ hinv) := inferInstance

def coefficientInclusion : Coefficients V →* ℂˣ := (rootsOfUnity _ ℂ).subtype

/-- The representation on the original vector space, x ↦ z P(a). -/
def representation : Representation ℂ (Cover N ρ hinv) V :=
  CocycleLinearization.representation N (cocycle N ρ hinv) (coefficientInclusion (V := V))
    (projective N ρ hinv) (projective_one N ρ hinv) (projective_mul N ρ hinv)

@[simp] theorem representation_apply (x : Cover N ρ hinv) :
    representation N ρ hinv x =
      (x.scalar : ℂˣ) • (projective N ρ hinv x.base : Module.End ℂ V) := by
  exact CocycleLinearization.representation_apply N (cocycle N ρ hinv)
    (coefficientInclusion (V := V)) (projective N ρ hinv)
    (projective_one N ρ hinv) (projective_mul N ρ hinv) x

@[simp] theorem representation_normal (n : N) :
    representation N ρ hinv (normalInclusion N (cocycle N ρ hinv) n) = ρ n :=
  CocycleLinearization.representation_normal N (cocycle N ρ hinv)
    (coefficientInclusion (V := V)) (projective N ρ hinv)
    (projective_one N ρ hinv) (projective_mul N ρ hinv) ρ (projective_normal N ρ hinv) n

theorem representation_comp_normal :
    (representation N ρ hinv).comp (normalInclusion N (cocycle N ρ hinv)) = ρ := by
  exact MonoidHom.ext (representation_normal N ρ hinv)

instance normal_restriction_irreducible : Representation.IsIrreducible
    ((representation N ρ hinv).comp (normal N (cocycle N ρ hinv)).subtype) := by
  let e := normalEquiv N (cocycle N ρ hinv)
  have he : ((representation N ρ hinv).comp
      (normal N (cocycle N ρ hinv)).subtype).comp e.toMonoidHom = ρ := by
    exact representation_comp_normal N ρ hinv
  let : Representation.IsIrreducible (((representation N ρ hinv).comp
      (normal N (cocycle N ρ hinv)).subtype).comp e.toMonoidHom) := he.symm ▸ inferInstance
  exact WreathTensor.irreducible_of_comp _ e.toMonoidHom

instance representation_irreducible :
    Representation.IsIrreducible (representation N ρ hinv) :=
  WreathTensor.irreducible_of_comp _ (normal N (cocycle N ρ hinv)).subtype

/-- A single actual linear character on the entire centralizer, not merely
the distinguished central coefficient subgroup. -/
def centralizerCharacter :
    Subgroup.centralizer (normal N (cocycle N ρ hinv) : Set (Cover N ρ hinv)) →* ℂˣ :=
  CentralizerScalar.character (normal N (cocycle N ρ hinv)) (representation N ρ hinv)

theorem representation_centralizer
    (c : Subgroup.centralizer (normal N (cocycle N ρ hinv) : Set (Cover N ρ hinv))) :
    representation N ρ hinv c.val =
      (centralizerCharacter N ρ hinv c : ℂ) • (1 : Module.End ℂ V) :=
  CentralizerScalar.representation_eq_scalar
    (normal N (cocycle N ρ hinv)) (representation N ρ hinv) c

end Feit.PerfectInvariantCoverR2
