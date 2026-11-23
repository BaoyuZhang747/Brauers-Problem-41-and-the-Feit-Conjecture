import Feit.TypeA4PairRankOneProductCellsR22

/-! Right multiplication of the two literal rank-one shapes by the
opposite root parameters. These formulas keep the original matrices and
derive every coefficient; generated-subgroup coverage is a separate step. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneCellStabilityR22
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusOppositeConjugationR21
open TypeA4PairCorootTorusR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRankOneConjugationR21 TypeA4PairRankOneUnitCalculusR22
open TypeA4PairRankOneGaussR22 TypeA4PairRankOneProductCellsR22

attribute [local instance] rootFintype

theorem coroot_opposite (k : Type*) [CommRing k] (i : Fin 8) (a : kˣ) (t : k) :
    corootUnit k (basisRoot i) a * oppositeRootHom k i (Multiplicative.ofAdd t) =
      oppositeRootHom k i (Multiplicative.ofAdd ((a⁻¹).val ^ 2 * t)) *
        corootUnit k (basisRoot i) a := by
  have hw : (((corootPoint k (basisRoot i) a) (basisRoot i).val).toMul⁻¹).val =
      (a⁻¹).val ^ 2 := by
    rw [corootPoint_apply, root_pairing_self, zpow_ofNat, ← inv_pow]
    rfl
  change torusUnit k (corootPoint k (basisRoot i) a) * _ =
    _ * torusUnit k (corootPoint k (basisRoot i) a)
  rw [torus_oppositeRootHom_commutation, hw]

theorem coroot_rankOneUnit (k : Type*) [CommRing k] (i : Fin 8) (a b : kˣ) :
    corootUnit k (basisRoot i) a * rankOneUnit k i b = rankOneUnit k i (a * b) := by
  rw [rankOneUnit_eq_coroot_mul k i b, ← mul_assoc, ← corootUnit_mul]
  exact (rankOneUnit_eq_coroot_mul k i (a * b)).symm

theorem weyl_mul_opposite_unit (k : Type*) [CommRing k] (i : Fin 8)
    (a b : kˣ) (s : k) :
    (rankOneUnit k i a * rootHom k i (Multiplicative.ofAdd s)) *
        oppositeRootHom k i (Multiplicative.ofAdd (b⁻¹).val) =
      oppositeRootHom k i (Multiplicative.ofAdd (-((a⁻¹).val ^ 2 * (s + b.val)))) *
        corootUnit k (basisRoot i) (a * b⁻¹) *
          rootHom k i (Multiplicative.ofAdd b.val) := by
  let X : k → (Matrix Index Index k)ˣ := fun t => rootHom k i (Multiplicative.ofAdd t)
  let Y : k → (Matrix Index Index k)ˣ := fun t => oppositeRootHom k i (Multiplicative.ofAdd t)
  let N := rankOneUnit k i
  let H := corootUnit k (basisRoot i)
  have hX (v w : k) : X (v + w) = X v * X w := by
    change rootHom k i (Multiplicative.ofAdd (v + w)) = _
    rw [ofAdd_add, map_mul]
  have hy : Y (b⁻¹).val = X b.val * (N b)⁻¹ * X b.val :=
    oppositeRootHom_unit_decomposition k i b
  have hc : N a * X (s + b.val) * (N a)⁻¹ =
      Y (-((a⁻¹).val ^ 2 * (s + b.val))) :=
    rankOneUnit_rootHom_conjugation k i a (s + b.val)
  have hr : N a * (N b)⁻¹ = H (a * b⁻¹) := rankOneUnit_ratio k i a b
  change (N a * X s) * Y (b⁻¹).val =
    Y (-((a⁻¹).val ^ 2 * (s + b.val))) * H (a * b⁻¹) * X b.val
  calc
    (N a * X s) * Y (b⁻¹).val = N a * (X s * X b.val) * (N b)⁻¹ * X b.val := by
      rw [hy]
      simp only [mul_assoc]
    _ = N a * X (s + b.val) * (N b)⁻¹ * X b.val := by rw [← hX]
    _ = (N a * X (s + b.val) * (N a)⁻¹) *
        (N a * (N b)⁻¹) * X b.val := by simp only [mul_assoc, inv_mul_cancel_left]
    _ = _ := by rw [hc, hr]

theorem regular_mul_opposite_nonsingular (k : Type*) [Field k] (i : Fin 8)
    (a : kˣ) (v s t : k) (hu : 1 + s * t ≠ 0) :
    (oppositeRootHom k i (Multiplicative.ofAdd v) * corootUnit k (basisRoot i) a *
        rootHom k i (Multiplicative.ofAdd s)) * oppositeRootHom k i (Multiplicative.ofAdd t) =
      oppositeRootHom k i
        (Multiplicative.ofAdd (v + (a⁻¹).val ^ 2 * (t / (1 + s * t)))) *
          corootUnit k (basisRoot i) (a * Units.mk0 (1 + s * t) hu) *
            rootHom k i (Multiplicative.ofAdd (s / (1 + s * t))) := by
  let X : k → (Matrix Index Index k)ˣ := fun r => rootHom k i (Multiplicative.ofAdd r)
  let Y : k → (Matrix Index Index k)ˣ := fun r => oppositeRootHom k i (Multiplicative.ofAdd r)
  let H := corootUnit k (basisRoot i)
  let u : kˣ := Units.mk0 (1 + s * t) hu
  let q : k := t / (1 + s * t)
  let r : k := s / (1 + s * t)
  have hY (b c : k) : Y (b + c) = Y b * Y c := by
    change oppositeRootHom k i (Multiplicative.ofAdd (b + c)) = _
    rw [ofAdd_add, map_mul]
  have hg : X s * Y t = Y q * H u * X r := gauss k i s t hu
  have hh : H a * Y q = Y ((a⁻¹).val ^ 2 * q) * H a := coroot_opposite k i a q
  have hm : H a * H u = H (a * u) := (corootUnit_mul k (basisRoot i) a u).symm
  change (Y v * H a * X s) * Y t = Y (v + (a⁻¹).val ^ 2 * q) * H (a * u) * X r
  calc
    (Y v * H a * X s) * Y t = Y v * H a * (X s * Y t) := by simp only [mul_assoc]
    _ = Y v * H a * (Y q * H u * X r) := by rw [hg]
    _ = Y v * (H a * Y q) * H u * X r := by simp only [mul_assoc]
    _ = Y v * (Y ((a⁻¹).val ^ 2 * q) * H a) * H u * X r := by rw [hh]
    _ = (Y v * Y ((a⁻¹).val ^ 2 * q)) * (H a * H u) * X r := by simp only [mul_assoc]
    _ = _ := by rw [← hY, hm]

theorem regular_mul_opposite_singular (k : Type*) [Field k] (i : Fin 8)
    (a : kˣ) (v s t : k) (hu : 1 + s * t = 0) :
    (oppositeRootHom k i (Multiplicative.ofAdd v) * corootUnit k (basisRoot i) a *
        rootHom k i (Multiplicative.ofAdd s)) * oppositeRootHom k i (Multiplicative.ofAdd t) =
      rankOneUnit k i (a * Units.mk0 s (singular_parameter_ne_zero k s t hu)) *
        rootHom k i (Multiplicative.ofAdd (-((a.val * s) ^ 2 * v) - s)) := by
  let X : k → (Matrix Index Index k)ˣ := fun r => rootHom k i (Multiplicative.ofAdd r)
  let Y : k → (Matrix Index Index k)ˣ := fun r => oppositeRootHom k i (Multiplicative.ofAdd r)
  let H := corootUnit k (basisRoot i)
  let N := rankOneUnit k i
  let b : kˣ := Units.mk0 s (singular_parameter_ne_zero k s t hu)
  have hX (r q : k) : X (r + q) = X r * X q := by
    change rootHom k i (Multiplicative.ofAdd (r + q)) = _
    rw [ofAdd_add, map_mul]
  have hg : X s * Y t = N b * X (-s) := singular k i s t hu
  have hh : H a * N b = N (a * b) := coroot_rankOneUnit k i a b
  have hn : Y v * N (a * b) = N (a * b) * X (-((a.val * s) ^ 2 * v)) :=
    oppositeRootHom_rankOneUnit k i (a * b) v
  change (Y v * H a * X s) * Y t = N (a * b) * X (-((a.val * s) ^ 2 * v) - s)
  calc
    (Y v * H a * X s) * Y t = Y v * H a * (X s * Y t) := by simp only [mul_assoc]
    _ = Y v * H a * (N b * X (-s)) := by rw [hg]
    _ = Y v * (H a * N b) * X (-s) := by simp only [mul_assoc]
    _ = (Y v * N (a * b)) * X (-s) := by rw [hh]
    _ = (N (a * b) * X (-((a.val * s) ^ 2 * v))) * X (-s) := by rw [hn]
    _ = _ := by rw [mul_assoc, ← hX]; simp only [sub_eq_add_neg]

end Feit.TypeA4PairRankOneCellStabilityR22
