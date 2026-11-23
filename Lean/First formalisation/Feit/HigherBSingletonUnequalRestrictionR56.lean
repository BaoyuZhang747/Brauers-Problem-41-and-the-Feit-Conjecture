import Feit.HigherBSingletonNormalQuotientR56
import Feit.MatrixSimilarityKernelsR3
import Feit.BlockDiagonalKernelProfilesR6
import Feit.E7OddConnectedInvolutionSeriesR39

/-! The unequal-eigenspace involution branch of odd_type_b_quasiisolated.tex.
The literal diagonal parameter has +1 multiplicity 2a and -1 multiplicity
2b. Kernel dimensions, rather than traces in the coefficient field, separate
it from its central negative when a<b. The actual normal/Omega quotient and
the existing index-two Clifford theorem construct the restriction of the
SAME theta. The dual matrix identification, ordinary series partition and
central-isogeny twist dictionary remain precise original application data.
Equal-rank label exchange, order four, Spin and cover trace remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Matrix MatrixGroups BigOperators Classical
namespace Feit.HigherBSingletonUnequalRestrictionR56
open MatrixEigenKernelCoefficientsR3
open HigherBSingletonSplitOrthogonalR55 HigherBSingletonOrthogonalFieldModelR55
open HigherBSingletonOriginalOmegaR55 HigherBSingletonNormalQuotientR56

private abbrev blockSize (a b : ℕ) (s : Bool) : ℕ := if s then 2*b else 2*a

/-- The original two eigenspaces, with no trace-based rank inference. -/
def parameter (K : Type) [Field K] (a b : ℕ) :
    Matrix (Σ s : Bool, Fin (blockSize a b s)) (Σ s : Bool, Fin (blockSize a b s)) K :=
  Matrix.blockDiagonal' (fun s =>
    (if s then (-1 : K) else 1) • (1 : Matrix (Fin (blockSize a b s)) (Fin (blockSize a b s)) K))

private theorem scalar_profile_one {K I : Type} [Field K]
    [Fintype I] [DecidableEq I] (c t : K) :
    profile (c • (1 : Matrix I I K)) t 1 =
      if c-t=0 then Fintype.card I else 0 := by
  classical
  unfold profile eigenKernel
  rw [pow_one, ← sub_smul]
  by_cases h : c-t=0
  · rw [if_pos h, h, zero_smul, Matrix.mulVecLin_zero, LinearMap.ker_zero,
      finrank_top, Module.finrank_pi]
  · have hk : LinearMap.ker ((c-t) • (1 : Matrix I I K)).mulVecLin = ⊥ := by
      ext v
      change (((c-t) • (1 : Matrix I I K)) *ᵥ v = 0) ↔ v=0
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero, h,
        false_or]
    rw [if_neg h, hk]
    exact finrank_bot K (I → K)

theorem parameter_plus_dimension (K : Type) [Field K] (a b : ℕ)
    (h2 : (2 : K) ≠ 0) : profile (parameter K a b) 1 1 = 2*a := by
  have hm : (-1 : K)-1 ≠ 0 := by
    have he : (-1 : K)-1 = -(2 : K) := by ring
    rw [he]
    exact neg_ne_zero.mpr h2
  unfold parameter
  rw [BlockDiagonalKernelProfilesR6.profile_blockDiagonal, Fintype.sum_bool]
  change profile ((-1 : K) • (1 : Matrix (Fin (2*b)) (Fin (2*b)) K)) 1 1 +
    profile ((1 : K) • (1 : Matrix (Fin (2*a)) (Fin (2*a)) K)) 1 1 = 2*a
  rw [scalar_profile_one, scalar_profile_one]
  simp [hm]

theorem parameter_minus_dimension (K : Type) [Field K] (a b : ℕ)
    (h2 : (2 : K) ≠ 0) : profile (parameter K a b) (-1) 1 = 2*b := by
  have hp : (1 : K)-(-1) ≠ 0 := by
    simpa only [sub_neg_eq_add, one_add_one_eq_two] using h2
  unfold parameter
  rw [BlockDiagonalKernelProfilesR6.profile_blockDiagonal, Fintype.sum_bool]
  change profile ((-1 : K) • (1 : Matrix (Fin (2*b)) (Fin (2*b)) K)) (-1) 1 +
    profile ((1 : K) • (1 : Matrix (Fin (2*a)) (Fin (2*a)) K)) (-1) 1 = 2*b
  rw [scalar_profile_one, scalar_profile_one]
  rw [if_pos (sub_self (-1 : K)), if_neg hp, Fintype.card_fin, add_zero]

private theorem negative_parameter_plus_dimension (K : Type) [Field K]
    (a b : ℕ) (h2 : (2 : K) ≠ 0) :
    profile (-parameter K a b) 1 1 = 2*b := by
  have hm : (-1 : K)-1 ≠ 0 := by
    have he : (-1 : K)-1 = -(2 : K) := by ring
    rw [he]
    exact neg_ne_zero.mpr h2
  have he : -parameter K a b = Matrix.blockDiagonal' (fun s =>
      (if s then (1 : K) else -1) •
        (1 : Matrix (Fin (blockSize a b s)) (Fin (blockSize a b s)) K)) := by
    unfold parameter
    rw [← Matrix.blockDiagonal'_neg]
    congr 1
    funext s
    cases s <;> simp
  rw [he, BlockDiagonalKernelProfilesR6.profile_blockDiagonal, Fintype.sum_bool]
  change profile ((1 : K) • (1 : Matrix (Fin (2*b)) (Fin (2*b)) K)) 1 1 +
    profile ((-1 : K) • (1 : Matrix (Fin (2*a)) (Fin (2*a)) K)) 1 1 = 2*b
  rw [scalar_profile_one, scalar_profile_one]
  rw [if_pos (sub_self (1 : K)), if_neg hm, Fintype.card_fin, add_zero]

/-- Unequal original eigenspace dimensions rule out conjugacy to -y in
every odd characteristic, including when their traces coincide. -/
theorem parameter_not_conjugate {K H : Type} [Field K] [Group H]
    (a b : ℕ) (hab : a<b) (h2 : (2 : K) ≠ 0)
    (rep : H →* (Matrix (Σ s : Bool, Fin (blockSize a b s))
      (Σ s : Bool, Fin (blockSize a b s)) K)ˣ)
    (y z : H) (hy : (rep y).val = parameter K a b)
    (hz : (rep z).val = -1) : ¬ IsConj y (z*y) := by
  intro hc
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  have hm := congrArg (fun u : H => (rep u).val) hg
  simp only [map_mul, map_inv, Units.val_mul] at hm
  rw [hy,hz,neg_one_mul] at hm
  have hd := MatrixSimilarityKernelsR3.generalized_kernel_finrank_conjugate
    (rep g) (parameter K a b) 1 1
  change profile (parameter K a b) 1 1 =
    profile ((rep g).val * parameter K a b * ((rep g)⁻¹).val) 1 1 at hd
  rw [hm, parameter_plus_dimension K a b h2,
    negative_parameter_plus_dimension K a b h2] at hd
  omega

variable (k : Type) [Field k] [Finite k] (n : ℕ)
  (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]

local notation "D0" => normal k n F
local notation "S0" => omega k n F
local instance omegaNormal : (S0).Normal := omega_normal k n F

/-- The prescribed ordinary theta has an irreducible restriction to the
literal Omega of the same coordinate model. No rho or restriction equation
is supplied; the ordinary series and central-twist dictionary are explicit. -/
theorem exists_original_restriction
    (spin : orthogonal k n →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (h2 : (2 : k) ≠ 0) (hTaylor : TaylorKernelStatement k n spin)
    (hreflection : ∀ u, spin (HigherBSingletonThirdPlaneR55.reflection k n u) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range u)
    (hSL3 : Group.IsPerfect (SL(3,k)))
    (epsilon : D0 ⧸ (S0).subgroupOf D0 →* ℂˣ) (hne : epsilon ≠ 1)
    {K H : Type} [Field K] [Group H]
    (a b : ℕ) (hab : a<b) (hK2 : (2 : K) ≠ 0)
    (rep : H →* (Matrix (Σ s : Bool, Fin (blockSize a b s))
      (Σ s : Bool, Fin (blockSize a b s)) K)ˣ)
    (y z : H) (hy : (rep y).val = parameter K a b)
    (hz : (rep z).val = -1)
    (series : H → Set (Irr D0))
    (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (series t) (series u))
    (htwist : ∀ chi ∈ series y,
      chi.twist (epsilon.comp (QuotientGroup.mk' ((S0).subgroupOf D0))) ∈ series (z*y))
    (theta : Irr D0) (htheta : theta ∈ series y) :
    ∃ rho : OrdinaryIrreducibleCharacter S0,
      ∀ s : S0, rho.character s =
        theta (Subgroup.inclusion (omega_le_normal k n F) s) := by
  classical
  have hindex := normal_omega_index_two k n F spin hreflection hSL3 h2 hTaylor
  have hdis := hpartition y (z*y) (parameter_not_conjugate a b hab hK2 rep y z hy hz)
  obtain ⟨rho,hrho⟩ := E7OddConnectedInvolutionSeriesR39.actual_restriction
    ((S0).subgroupOf D0) (series y) (series (z*y)) epsilon hindex hne hdis htwist htheta
  let e := Subgroup.subgroupOfEquivOfLe (omega_le_normal k n F)
  refine ⟨rho.pullback e.symm.toMonoidHom e.symm.surjective, ?_⟩
  intro s
  exact congrFun hrho (e.symm s)

end Feit.HigherBSingletonUnequalRestrictionR56
