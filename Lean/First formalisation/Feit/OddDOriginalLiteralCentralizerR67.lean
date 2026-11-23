import Feit.OddDOriginalCentralizerThetaR58
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Literal original Case B centralizer maps.

The ambient group is the SAME regular quotient of Spin points times its
external torus. The X stabilizer is constructed using the SAME matrix cover,
and intersected with the centralizer of the SAME cocharacter image.

The centre-cover scalar formula is an explicit original-model dictionary.
It is not supplied by the primitive Clifford-word registration alone.
No classification C = E Z_T, component count, or individual rational lift is
assumed or reproved here. Identification of E/B0/volume and the original
count/component dictionaries with this literal subgroup remains separate.
-/

noncomputable section
open scoped Classical
set_option Elab.async false

namespace Feit.OddDOriginalLiteralCentralizerR67
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalOrthogonalOddChainsR58 FiniteFieldFixedMatricesR3

variable {H T G : Type} {S Fq K : Type*} [Group H] [CommGroup T] [Group G]
  [Fintype S] [DecidableEq S] [Field Fq] [Finite Fq] [Field K]
  [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (j : Subgroup.center H →* T) (lengths : S → ℕ)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (Xmatrix : ChainMatrix (F := Fq) lengths)

private def spinXStabilizer : Subgroup H :=
  (MulAction.stabilizer (ConjAct (ChainMatrix (F := K) lengths)ˣ)
    (Xmatrix.map (algebraMap Fq K))).comap
      (ConjAct.toConjAct.toMonoidHom.comp piK)

private theorem spinX_mem_iff (h : H) :
    h ∈ spinXStabilizer lengths piK Xmatrix ↔
      (piK h).val * Xmatrix.map (algebraMap Fq K) * ((piK h)⁻¹).val =
        Xmatrix.map (algebraMap Fq K) := Iff.rfl

private def spinProductStabilizer : Subgroup (H × T) :=
  (spinXStabilizer lengths piK Xmatrix).comap (MonoidHom.fst H T)

private def regularXStabilizer : Subgroup ((H × T) ⧸ diagonalKernel j) :=
  (spinProductStabilizer (T := T) lengths piK Xmatrix).map
    (QuotientGroup.mk' (diagonalKernel j))

variable (gamma : Kˣ →* (H × T) ⧸ diagonalKernel j)

/-- The SAME X stabilizer intersected with the SAME gamma centralizer. -/
def centralizer : Subgroup ((H × T) ⧸ diagonalKernel j) :=
  regularXStabilizer j lengths piK Xmatrix ⊓ Subgroup.centralizer (Set.range gamma)

variable (hcenterScalar : ∀ z : Subgroup.center H, ∃ a : K,
  (piK (z : H)).val = a • (1 : ChainMatrix (F := K) lengths))

include hcenterScalar in
private theorem diagonal_in_spinProduct :
    diagonalKernel j ≤ spinProductStabilizer (T := T) lengths piK Xmatrix := by
  rintro _ ⟨z, rfl⟩
  change (z : H) ∈ spinXStabilizer lengths piK Xmatrix
  apply (spinX_mem_iff lengths piK Xmatrix (z : H)).mpr
  obtain ⟨a, ha⟩ := hcenterScalar z
  have hc : (piK (z : H)).val * Xmatrix.map (algebraMap Fq K) =
      Xmatrix.map (algebraMap Fq K) * (piK (z : H)).val := by
    rw [ha]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hc, mul_assoc, Units.mul_inv, mul_one]

include hcenterScalar in
private theorem regularX_mem_iff (h : H) (t : T) :
    QuotientGroup.mk' (diagonalKernel j) (h, t) ∈
        regularXStabilizer j lengths piK Xmatrix ↔
      (piK h).val * Xmatrix.map (algebraMap Fq K) * ((piK h)⁻¹).val =
        Xmatrix.map (algebraMap Fq K) := by
  constructor
  · rintro ⟨a, ha, he⟩
    have hd : a⁻¹ * (h, t) ∈ diagonalKernel j := QuotientGroup.eq.mp he
    have hh := (spinProductStabilizer (T := T) lengths piK Xmatrix).mul_mem ha
      (diagonal_in_spinProduct j lengths piK Xmatrix hcenterScalar hd)
    have heq : a * (a⁻¹ * (h, t)) = (h, t) := by group
    rw [heq] at hh
    exact (spinX_mem_iff lengths piK Xmatrix h).mp hh
  · intro hh
    exact ⟨(h, t), (spinX_mem_iff lengths piK Xmatrix h).mpr hh, rfl⟩

include hcenterScalar in
/-- Representative independence and the two literal defining equations. -/
theorem centralizer_iff (h : H) (t : T) :
    QuotientGroup.mk' (diagonalKernel j) (h, t) ∈
        centralizer j lengths piK Xmatrix gamma ↔
      ((piK h).val * Xmatrix.map (algebraMap Fq K) * ((piK h)⁻¹).val =
        Xmatrix.map (algebraMap Fq K)) ∧
      ∀ z : Kˣ, gamma z * QuotientGroup.mk' (diagonalKernel j) (h, t) =
        QuotientGroup.mk' (diagonalKernel j) (h, t) * gamma z := by
  constructor
  · intro hc
    refine ⟨(regularX_mem_iff j lengths piK Xmatrix hcenterScalar h t).mp hc.1, ?_⟩
    intro z
    exact Subgroup.mem_centralizer_iff.mp hc.2 (gamma z) ⟨z, rfl⟩
  · rintro ⟨hx, hg⟩
    refine ⟨(regularX_mem_iff j lengths piK Xmatrix hcenterScalar h t).mpr hx, ?_⟩
    exact Subgroup.mem_centralizer_iff.mpr (by rintro _ ⟨z, rfl⟩; exact hg z)

variable (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)
  (hcoverF : ∀ h, piK (FH h) =
    MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv Fq K) (piK h))
  (hgammaF : ∀ z : Kˣ,
    quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf (gamma z) =
      gamma (z ^ Nat.card Fq))

private theorem matrix_F_fixed :
    (Xmatrix.map (algebraMap Fq K)).map (qFrobeniusEquiv Fq K) =
      Xmatrix.map (algebraMap Fq K) := by
  ext a b
  change qFrobeniusEquiv Fq K (algebraMap Fq K (Xmatrix a b)) =
    algebraMap Fq K (Xmatrix a b)
  rw [qFrobeniusEquiv_apply]
  exact (pow_card_eq_iff_range (algebraMap Fq K) _).mpr ⟨Xmatrix a b, rfl⟩

include hcoverF in
private theorem spinX_F_stable (h : H)
    (hh : h ∈ spinXStabilizer lengths piK Xmatrix) :
    FH h ∈ spinXStabilizer lengths piK Xmatrix := by
  apply (spinX_mem_iff lengths piK Xmatrix (FH h)).mpr
  have he := congrArg (fun M : ChainMatrix (F := K) lengths =>
      M.map (qFrobeniusEquiv Fq K)) ((spinX_mem_iff lengths piK Xmatrix h).mp hh)
  rw [Matrix.map_mul, Matrix.map_mul, matrix_F_fixed lengths Xmatrix] at he
  rw [hcoverF]
  change (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv Fq K) (piK h)).val *
      Xmatrix.map (algebraMap Fq K) *
      (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv Fq K) (piK h)).inv =
        Xmatrix.map (algebraMap Fq K)
  rw [MatrixGraphFrobeniusR3.coefficients_val, MatrixGraphFrobeniusR3.coefficients_inv]
  exact he

/-- The actual finite-field Frobenius equivalence supplies q-power preimages. -/
private theorem q_power_preimage (z : Kˣ) : ∃ w : Kˣ, w ^ Nat.card Fq = z := by
  let e : Kˣ ≃* Kˣ := Units.mapEquiv (qFrobeniusEquiv Fq K).toMulEquiv
  obtain ⟨w, hw⟩ := e.surjective z
  refine ⟨w, ?_⟩
  apply Units.ext
  have hv := congrArg (fun u : Kˣ => (u : K)) hw
  change qFrobeniusEquiv Fq K (w : K) = (z : K) at hv
  simpa only [qFrobeniusEquiv_apply, Units.val_pow_eq_pow_val] using hv

include hcoverF hgammaF in
theorem centralizer_F_stable (a : (H × T) ⧸ diagonalKernel j)
    (ha : a ∈ centralizer j lengths piK Xmatrix gamma) :
    quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf a ∈
      centralizer j lengths piK Xmatrix gamma := by
  constructor
  · obtain ⟨⟨h, t⟩, hx, he⟩ := ha.1
    refine ⟨(FH h, FT t), spinX_F_stable lengths piK Xmatrix FH hcoverF h hx, ?_⟩
    rw [← he] <;> rfl
  · apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := q_power_preimage (Fq := Fq) z
    have he := congrArg (quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf)
      (Subgroup.mem_centralizer_iff.mp ha.2 (gamma w) ⟨w, rfl⟩)
    simpa only [map_mul, hgammaF, hw] using he

/-- Restriction of the SAME positive Frobenius to the constructed subgroup. -/
def frobenius : centralizer j lengths piK Xmatrix gamma →*
    centralizer j lengths piK Xmatrix gamma where
  toFun a := ⟨quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf a.val,
    centralizer_F_stable j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF a.val a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

/-- Literal inclusion of fixed subgroup points into fixed ambient points. -/
def finiteInclusion :
    (frobenius j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF).eqLocus
      (MonoidHom.id _) →* targetFixed (diagonalKernel j) (FH.prodMap FT) hf where
  toFun a := ⟨a.val.val, congrArg Subtype.val a.property⟩
  map_one' := rfl
  map_mul' a b := rfl

variable (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)

/-- The SAME finite model inverse applied to the literal fixed inclusion. -/
def phi :
    (frobenius j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF).eqLocus
      (MonoidHom.id _) →* G :=
  model.symm.toMonoidHom.comp
    (finiteInclusion j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF)

/-- The literal external central torus belongs to both defining factors. -/
theorem torus_mem (t : T) : QuotientGroup.mk' (diagonalKernel j) (1, t) ∈
    centralizer j lengths piK Xmatrix gamma := by
  constructor
  · refine ⟨(1, t), ?_, rfl⟩
    exact (spinXStabilizer lengths piK Xmatrix).one_mem
  · apply Subgroup.mem_centralizer_iff.mpr
    intro b _hb
    obtain ⟨⟨h, u⟩, rfl⟩ := QuotientGroup.mk'_surjective (diagonalKernel j) b
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext ((mul_one h).trans (one_mul h).symm) (mul_comm u t)

/-- The original inclusion, injection and Frobenius/model squares are derived. -/
theorem inclusion_facts :
    Function.Injective (centralizer j lengths piK Xmatrix gamma).subtype ∧
    Function.Injective (phi j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF model) ∧
    (∀ c, ((frobenius j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF c :
        centralizer j lengths piK Xmatrix gamma) : (H × T) ⧸ diagonalKernel j) =
      quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf c) ∧
    (∀ c, (model (phi j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF model c)).val =
      (c.val : (H × T) ⧸ diagonalKernel j)) ∧
    (∀ t : T, QuotientGroup.mk' (diagonalKernel j) (1, t) ∈
      (centralizer j lengths piK Xmatrix gamma).subtype.range) := by
  refine ⟨Subtype.coe_injective, ?_, (fun _ => rfl), ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have hi : finiteInclusion j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF a =
        finiteInclusion j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF b :=
      model.symm.injective hab
    exact congrArg
      (fun x : targetFixed (diagonalKernel j) (FH.prodMap FT) hf => x.val) hi
  · intro c
    exact congrArg Subtype.val (model.apply_symm_apply
      (finiteInclusion j lengths piK Xmatrix gamma FH FT hf hcoverF hgammaF c))
  · intro t
    exact ⟨⟨_, torus_mem j lengths piK Xmatrix gamma t⟩, rfl⟩

include hcenterScalar in
/-- The existing universal representative matrix dictionary follows from C. -/
theorem matrix_input :
    OddDOriginalCentralizerThetaR58.OriginalCentralizerMatrixInput j
      (centralizer j lengths piK Xmatrix gamma).subtype lengths piK Xmatrix := by
  intro c h t he
  have hc : QuotientGroup.mk' (diagonalKernel j) (h, t) ∈
      centralizer j lengths piK Xmatrix gamma := by
    rw [he]
    exact c.property
  exact ((centralizer_iff j lengths piK Xmatrix gamma hcenterScalar h t).mp hc).1

end Feit.OddDOriginalLiteralCentralizerR67
