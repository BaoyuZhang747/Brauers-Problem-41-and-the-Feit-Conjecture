import Feit.TypeA4PairOrderFiveMatrixPointR21
import Feit.TypeA4PairRankOneFactorizationR21
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Exact centralization of the SAME order-five matrix point by the existing
simple and opposite root parameters. Parameter injectivity turns the actual
torus conjugation formulas into an if-and-only-if criterion. The original
integral root basis then supplies a noncommuting root element, so the point
centralizer in rootGenerated is proper. No centralizer classification or
finite-E8 identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairMatrixPointCentralizerR22
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairTorusOppositeConjugationR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairOrderFivePointR20 TypeA4PairOrderFiveMatrixPointR21
open TypeA4PairKernelRootsR20

attribute [local instance] rootFintype

variable {k : Type*} [Field k]

private theorem parameter_commute_iff {G : Type*} [Group G]
    (x : Multiplicative k →* G) (hx : Function.Injective x) (z : G) (a : kˣ)
    (hact : ∀ s : k, z * x (Multiplicative.ofAdd s) =
      x (Multiplicative.ofAdd (a.val * s)) * z) (s : k) :
    Commute z (x (Multiplicative.ofAdd s)) ↔ s = 0 ∨ a = 1 := by
  constructor
  · intro h
    by_cases hs : s = 0
    · exact Or.inl hs
    · have hp : a.val * s = s := by
        have he := hx (mul_right_cancel ((hact s).symm.trans h.eq))
        exact congrArg Multiplicative.toAdd he
      exact Or.inr (Units.ext ((mul_eq_right₀ hs).mp hp))
  · rintro (hs | ha)
    · change z * x (Multiplicative.ofAdd s) = x (Multiplicative.ofAdd s) * z
      simpa only [hs, mul_zero] using hact s
    · change z * x (Multiplicative.ofAdd s) = x (Multiplicative.ofAdd s) * z
      simpa only [ha, Units.val_one, one_mul] using hact s

variable {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem matrixPoint_commute_rootHom_iff (i : Fin 8) (s : k) :
    Commute (matrixPoint hζ) (rootHom k i (Multiplicative.ofAdd s)) ↔
      s = 0 ∨ rootResidue (basisRoot i).val = 0 := by
  have h := parameter_commute_iff (rootHom k i) (rootHom_injective k i)
    (matrixPoint hζ) ((point hζ (basisRoot i).val).toMul)
    (fun t => torus_rootHom_commutation k (point hζ) i t) s
  rw [point_unit_eq_one_iff] at h
  exact h

theorem matrixPoint_commute_oppositeRootHom_iff (i : Fin 8) (s : k) :
    Commute (matrixPoint hζ) (oppositeRootHom k i (Multiplicative.ofAdd s)) ↔
      s = 0 ∨ rootResidue (basisRoot i).val = 0 := by
  have h := parameter_commute_iff (oppositeRootHom k i) (oppositeRootHom_injective k i)
    (matrixPoint hζ) ((point hζ (basisRoot i).val).toMul)⁻¹
    (fun t => torus_oppositeRootHom_commutation k (point hζ) i t) s
  rw [inv_eq_one, point_unit_eq_one_iff] at h
  exact h

theorem exists_noncommuting_root :
    ∃ i : Fin 8, ¬ Commute (matrixPoint hζ)
      (rootHom k i (Multiplicative.ofAdd (1 : k))) := by
  by_contra h
  push_neg at h
  apply point_ne_zero hζ
  apply AddMonoidHom.toIntLinearMap_injective
  apply rootBasis.ext
  intro i
  change point hζ (rootBasis i) = 0
  have hi := (matrixPoint_commute_rootHom_iff hζ i 1).mp (h i)
  exact (point_eq_zero_iff hζ (rootBasis i)).mpr (hi.resolve_left one_ne_zero)

def pointCentralizer : Subgroup (rootGenerated k) :=
  (Subgroup.centralizer ({matrixPoint hζ} : Set (Matrix Index Index k)ˣ)).comap
    (rootGenerated k).subtype

theorem mem_pointCentralizer (u : rootGenerated k) :
    u ∈ pointCentralizer hζ ↔ Commute (matrixPoint hζ) u.val := by
  change (∀ v ∈ ({matrixPoint hζ} : Set (Matrix Index Index k)ˣ),
    v * u.val = u.val * v) ↔ _
  constructor
  · intro hu
    exact hu _ rfl
  · rintro hu v rfl
    exact hu.eq

theorem pointCentralizer_ne_top : pointCentralizer hζ ≠ ⊤ := by
  intro htop
  obtain ⟨i, hi⟩ := exists_noncommuting_root hζ
  let u : rootGenerated k :=
    ⟨rootHom k i (Multiplicative.ofAdd (1 : k)), rootHom_mem k i 1⟩
  have hu : u ∈ pointCentralizer hζ := by rw [htop]; trivial
  exact hi ((mem_pointCentralizer hζ u).mp hu)

end Feit.TypeA4PairMatrixPointCentralizerR22
