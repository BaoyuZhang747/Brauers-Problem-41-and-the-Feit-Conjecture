import Feit.TypeA4PairRootTorusSeparatorR24
import Feit.TypeA4PairPositiveWordSimpleLabelR24
import Feit.TypeA4PairPositiveFactorNormalR23

/-! Torus-fixed equations distinguish the local K_j and X_j coordinates of
an already-positive element. The scalar and factor are chosen over k first.
The equations are derived for every literal word-root below; they are an
internal induction tool, not a new global root-group or membership input. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveKernelTorusR24
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairWordRootCentralizerR22
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveSimpleDecompositionR23
open TypeA4PairPositiveFactorIntersectionR23 TypeA4PairPositiveFactorNormalR23
open TypeA4PairRootLinearHeightR23 TypeA4PairPositiveFactorHeightR23
open TypeA4PairRootFieldEmbeddingR22 TypeA4PairWordRootFieldDescentR22
open TypeA4PairPositiveWordSimpleLabelR24 TypeA4PairRootTorusSeparatorR24
open FiniteFieldFixedMatricesR3 RationalFunctionSeparatingUnitR23

attribute [local instance] rootFintype

theorem unitEmbedding_mem_factor {E L : Type*} [Field E] [Field L]
    (e : E →+* L) (j : Fin 8) (g : (Matrix Index Index E)ˣ)
    (hg : g ∈ positiveConjugateGenerated E j) :
    unitEmbedding e g ∈ positiveConjugateGenerated L j := by
  have hle : positiveConjugateGenerated E j ≤
      (positiveConjugateGenerated L j).comap (unitEmbedding e) := by
    apply (Subgroup.closure_le _).mpr
    rintro u ⟨⟨⟨i, hji⟩, t, s⟩, rfl⟩
    change unitEmbedding e
      (rootHom E j (Multiplicative.ofAdd t) * rootHom E i (Multiplicative.ofAdd s) *
        (rootHom E j (Multiplicative.ofAdd t))⁻¹) ∈ positiveConjugateGenerated L j
    rw [map_mul, map_mul, map_inv, unitEmbedding_rootHom, unitEmbedding_rootHom]
    exact conjugate_root_mem L j i hji (e t) (e s)
  exact hle hg

variable (k : Type*) [Field k]

def KernelTorusFixed (beta : glued) (g : (Matrix Index Index k)ˣ) : Prop :=
  ∀ ell : glued →ₗ[ℤ] ℤ, ell beta = 0 →
    Commute (torusUnit (RatFunc k) (heightCharacter (variableUnit k) ell))
      (unitEmbedding (RatFunc.C : k →+* RatFunc k) g)

theorem kernelTorusFixed_neg_label (beta : glued) (g : (Matrix Index Index k)ˣ)
    (hg : KernelTorusFixed k beta g) : KernelTorusFixed k (-beta) g := by
  intro ell hell
  apply hg ell
  simpa only [map_neg, neg_eq_zero] using hell

theorem kernelTorusFixed_wordRootHom (w : List (Fin 8)) (i : Fin 8) (a : k) :
    KernelTorusFixed k (wordAction w (basisRoot i).val)
      (wordRootHom k w i (Multiplicative.ofAdd a)) := by
  intro ell hell
  let e : k →+* RatFunc k := RatFunc.C
  let q : (RatFunc k)ˣ := variableUnit k
  let t : glued →+ Additive (RatFunc k)ˣ := heightCharacter q ell
  have ht : (t (wordAction w (basisRoot i).val)).toMul.val = 1 := by
    change (q ^ ell (wordAction w (basisRoot i).val)).val = 1
    rw [hell, zpow_zero, Units.val_one]
  have hc : torusUnit (RatFunc k) t *
      unitEmbedding e (wordRootHom k w i (Multiplicative.ofAdd a)) *
        (torusUnit (RatFunc k) t)⁻¹ =
      unitEmbedding e (wordRootHom k w i (Multiplicative.ofAdd a)) := by
    rw [unitEmbedding_wordRootHom, torus_wordRootHom_conjugation, ht, one_mul]
  exact (mul_inv_eq_iff_eq_mul).mp hc

theorem exists_simple_parameter_of_kernel_fixed (j : Fin 8)
    (g : (Matrix Index Index k)ˣ) (hg : g ∈ positiveGenerated k)
    (hfixed : KernelTorusFixed k (basisRoot j).val g) :
    ∃ b : k, g = rootHom k j (Multiplicative.ofAdd b) := by
  obtain ⟨c, hc, b, hfac⟩ := exists_factorization k j g hg
  let e : k →+* RatFunc k := RatFunc.C
  let q : (RatFunc k)ˣ := variableUnit k
  let ell : glued →ₗ[ℤ] ℤ := partialHeight j
  let t : glued →+ Additive (RatFunc k)ˣ := heightCharacter q ell
  let T : (Matrix Index Index (RatFunc k))ˣ := torusUnit (RatFunc k) t
  let C : MulAut (Matrix Index Index (RatFunc k))ˣ := MulAut.conj T
  have hj : ell (basisRoot j).val = 0 :=
    (partialHeight_basis j j).trans (if_pos rfl)
  have htj : (t (basisRoot j).val).toMul.val = 1 := by
    change (q ^ ell (basisRoot j).val).val = 1
    rw [hj, zpow_zero, Units.val_one]
  have hfacL : unitEmbedding e g =
      unitEmbedding e c * rootHom (RatFunc k) j (Multiplicative.ofAdd (e b)) := by
    simpa only [map_mul, unitEmbedding_rootHom] using congrArg (unitEmbedding e) hfac
  have hCg : C (unitEmbedding e g) = unitEmbedding e g :=
    (hfixed ell hj).mul_inv_cancel
  have hCx : C (rootHom (RatFunc k) j (Multiplicative.ofAdd (e b))) =
      rootHom (RatFunc k) j (Multiplicative.ofAdd (e b)) := by
    change torusUnit (RatFunc k) t * _ * (torusUnit (RatFunc k) t)⁻¹ = _
    rw [torus_rootHom_conjugation, htj, one_mul]
  have hCc : C (unitEmbedding e c) = unitEmbedding e c := by
    have hh := congrArg C hfacL
    rw [map_mul, hCg, hCx] at hh
    exact mul_right_cancel (hh.symm.trans hfacL)
  change T * unitEmbedding e c * T⁻¹ = unitEmbedding e c at hCc
  have hTc : T * unitEmbedding e c = unitEmbedding e c * T := by
    calc
      T * unitEmbedding e c = (T * unitEmbedding e c * T⁻¹) * T := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = unitEmbedding e c * T := congrArg (fun u => u * T) hCc
  have hdiag : T.val = Matrix.diagonal
      (fun a => (q ^ indexHeight ell a).val) := by
    change (torusUnit (RatFunc k) t).val = _
    rw [torusUnit_val]
    apply congrArg Matrix.diagonal
    funext x
    exact heightCharacter_weight q ell x
  have hcomm := congrArg Units.val hTc
  change T.val * (unitEmbedding e c).val = (unitEmbedding e c).val * T.val at hcomm
  rw [hdiag] at hcomm
  have hcL : unitEmbedding e c = 1 := by
    apply HeightDiagonalRigidityR24.eq_one_of_support_diagonal_commutation
      (indexHeight ell) (fun n : ℤ => (q ^ n).val)
      (variableUnit_val_zpow_injective k) (unitEmbedding e c) ?_ hcomm
    intro x y hxy
    have hs := strictHeight_of_mem_factor k j c hc x y hxy
    change e (c.val x y) = (1 : Matrix Index Index (RatFunc k)) x y
    rw [hs]
    by_cases hxy' : x = y
    · subst y
      simp only [Matrix.one_apply_eq, map_one]
    · simp only [Matrix.one_apply_ne hxy', map_zero]
  have hc1 : c = 1 := unitEmbedding_injective e (hcL.trans (map_one (unitEmbedding e)).symm)
  exact ⟨b, by simpa only [hc1, one_mul] using hfac⟩

theorem mem_factor_of_kernel_fixed (r : Root) (j : Fin 8)
    (hpos : r.val ≠ (basisRoot j).val) (hneg : r.val ≠ -(basisRoot j).val)
    (g : (Matrix Index Index k)ˣ) (hg : g ∈ positiveGenerated k)
    (hfixed : KernelTorusFixed k r.val g) :
    g ∈ positiveConjugateGenerated k j := by
  obtain ⟨ell, hell, hj⟩ := exists_separator r j hpos hneg
  obtain ⟨c, hc, b, hfac⟩ := exists_factorization k j g hg
  let e : k →+* RatFunc k := RatFunc.C
  let q : (RatFunc k)ˣ := variableUnit k
  let t : glued →+ Additive (RatFunc k)ˣ := heightCharacter q ell
  let T : (Matrix Index Index (RatFunc k))ˣ := torusUnit (RatFunc k) t
  let C : MulAut (Matrix Index Index (RatFunc k))ˣ := MulAut.conj T
  let z : RatFunc k := (q ^ ell (basisRoot j).val).val
  have hcL : unitEmbedding e c ∈ positiveConjugateGenerated (RatFunc k) j :=
    unitEmbedding_mem_factor e j c hc
  have hT : T ∈ TypeA4PairQuarterTurnTorusInversionR22.matrixTorus (RatFunc k) := ⟨Multiplicative.ofAdd t, rfl⟩
  have hCc : C (unitEmbedding e c) ∈ positiveConjugateGenerated (RatFunc k) j :=
    (Subgroup.mem_normalizer_iff.mp
      (matrixTorus_le_normalizer_factor (RatFunc k) j hT) (unitEmbedding e c)).mp hcL
  have hfacL : unitEmbedding e g =
      unitEmbedding e c * rootHom (RatFunc k) j (Multiplicative.ofAdd (e b)) := by
    simpa only [map_mul, unitEmbedding_rootHom] using congrArg (unitEmbedding e) hfac
  have hCg : C (unitEmbedding e g) = unitEmbedding e g :=
    (hfixed ell hell).mul_inv_cancel
  have hCx : C (rootHom (RatFunc k) j (Multiplicative.ofAdd (e b))) =
      rootHom (RatFunc k) j (Multiplicative.ofAdd (z * e b)) :=
    torus_rootHom_conjugation (RatFunc k) t j (e b)
  have he : C (unitEmbedding e c) *
      rootHom (RatFunc k) j (Multiplicative.ofAdd (z * e b)) =
      unitEmbedding e c * rootHom (RatFunc k) j (Multiplicative.ofAdd (e b)) := by
    have hh := congrArg C hfacL
    rw [map_mul, hCg, hCx] at hh
    exact hh.symm.trans hfacL
  have hbL : z * e b = e b :=
    ((factorization_eq_iff (RatFunc k) j (C (unitEmbedding e c))
      (unitEmbedding e c) hCc hcL (z * e b) (e b)).mp he).2
  have hz : z ≠ 1 := by
    intro hz
    apply hj
    apply variableUnit_val_zpow_injective k
    simpa only [zpow_zero, Units.val_one] using hz
  have hbL0 : e b = 0 := by
    by_contra hb
    exact hz ((mul_eq_right₀ hb).mp hbL)
  have hb0 : b = 0 := e.injective (hbL0.trans (map_zero e).symm)
  have hgc : g = c := by
    simpa only [hb0, ofAdd_zero, map_one, mul_one] using hfac
  rw [hgc]
  exact hc

end Feit.TypeA4PairPositiveKernelTorusR24
