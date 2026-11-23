import Feit.MatrixComponentSemilinearCorrectionR15
import Feit.SourceHeckeNestedRangeR15
import Feit.RepresentationInnerTransportR14
import Feit.SourceHeckeRangeCarrierR14
import Feit.CyclicAutomorphismRepresentationR14
import Feit.CyclicLiftQuotientR14

/-! The original primitive carrier receives the selected-component correction.
Only innerness on its selected simple factor is assumed. Its matrix unit B is
never made into a unit on the full original carrier. Original J power/covariance,
the rational split action and the stated coefficient fixedness are still
intermediate source obligations; this is not a gallery-recognition theorem. -/

noncomputable section
namespace Feit.SourceHeckeSelectedPrimitiveExtensionR15

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open MatrixComponentPrimitiveCorrectionR15 MatrixComponentSemilinearCorrectionR15
open HeckeBlockRangeCorrectionR14 CyclicAutomorphismAmbient CyclicLiftGeometryR14

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (d : ι → Type*)
  [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) d)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (e : A) (he : IsPrimitive e) (i : ι) (hi : eA e i ≠ 0)
  (φ : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map φ.toMonoidHom = L) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (r : ℕ) (horder : orderOf φ = r) (hfix : φ n = n) (hnpow : n ^ r ∈ L)
  (J : (Module.End K V)ˣ)
  (hJcov : ∀ g, (J : Module.End K V) * ρ g * ↑J⁻¹ = ρ (n * φ g * n⁻¹))
  (hJpow : (J : Module.End K V) ^ r = ρ (n ^ r))
  (B : (Matrix (d i) (d i) K)ˣ) (hBpow : B ^ r = 1)
  (hinner : ∀ M : Matrix (d i) (d i) K,
    (RepresentationInnerTransportR14.corrected ρ n J : Module.End K V) *
      (component d ρ (matrixDecomposition d eA ρ α) i M).toLinearMap *
      ↑(RepresentationInnerTransportR14.corrected ρ n J)⁻¹ =
    (component d ρ (matrixDecomposition d eA ρ α) i
      ((B : Matrix (d i) (d i) K) * M * (↑B⁻¹ : Matrix (d i) (d i) K))).toLinearMap)

local notation "D" => RepresentationInnerTransportR14.corrected ρ n J
local notation "Φ" => matrixDecomposition d eA ρ α
local notation "F" => image ρ α e
local notation "W" => LinearMap.range
  (Representation.IntertwiningMap.toLinearMap (image ρ α e))

variable (σ : K ≃+* K)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V)
  (hSρ : ∀ g x, S (ρ g x) = ρ g (S x))
  (hSF : ∀ x, S ((image ρ α e).toLinearMap x) = (image ρ α e).toLinearMap (S x))
  (hSE : ∀ x, S (component d ρ (matrixDecomposition d eA ρ α) i 1 x) =
    component d ρ (matrixDecomposition d eA ρ α) i 1 (S x))
  (hSB : ∀ x, S (component d ρ (matrixDecomposition d eA ρ α) i
      (B : Matrix (d i) (d i) K) x) =
    component d ρ (matrixDecomposition d eA ρ α) i (B : Matrix (d i) (d i) K) (S x))

include he hi horder hfix hJcov hJpow hBpow hinner hSρ hSE hSB

/-- The same original primitive range, source line and selected matrix B give
one prescribed irreducible extension; no global innerness premise is used. -/
theorem exists_extension :
    letI : ((lower φ L).subgroupOf (CyclicLiftQuotientR14.carrier φ L n)).Normal :=
      NormalizerCyclicQuotientR14.normal_in_carrier (lower φ L) (lift φ n)
        (lift_normalizes φ L n hL hn)
    ∀ ν : CyclicLiftQuotientR14.carrier φ L n ⧸
        (lower φ L).subgroupOf (CyclicLiftQuotientR14.carrier φ L n) →* Kˣ,
    (∀ x, S ((J : Module.End K V) x) =
      (ν (QuotientGroup.mk' ((lower φ L).subgroupOf
        (CyclicLiftQuotientR14.carrier φ L n)) (CyclicLiftQuotientR14.generator φ L n)) : K) •
        (J : Module.End K V) (S x)) →
    let ν' := CyclicLiftQuotientR14.transportedLine φ L n hL hn r horder hfix hnpow ν
    let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSF
    ∃ R : Representation K (Ambient φ) W,
      Representation.IsIrreducible R ∧ FiniteDimensional K W ∧
      (∀ g, R (SemidirectProduct.inl g) = (F).range.toRepresentation g) ∧
      (∀ x : W,
        (R (CyclicAutomorphismRepresentationR14.generatorElement φ) x : V) =
          ρ n⁻¹ ((J : Module.End K V)
            (component d ρ Φ i (↑B⁻¹ : Matrix (d i) (d i) K) (x : V)))) ∧
      (∀ a x, T (R a x) = (ν' (QuotientGroup.mk' (normal φ) a) : K) • R a (T x)) := by
  letI : ((lower φ L).subgroupOf (CyclicLiftQuotientR14.carrier φ L n)).Normal :=
    NormalizerCyclicQuotientR14.normal_in_carrier (lower φ L) (lift φ n)
      (lift_normalizes φ L n hL hn)
  intro ν hSJ
  dsimp only
  let ν' := CyclicLiftQuotientR14.transportedLine φ L n hL hn r horder hfix hnpow ν
  let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSF
  let ρe : Representation K G W := (F).range.toRepresentation
  have hs := SourceHeckeNestedRangeR15.image_support d eA ρ α e he i hi
  let C : (Module.End K W)ˣ := originalCorrection d ρ Φ i D B hinner F hs.1 hs.2
  have hDcov := RepresentationInnerTransportR14.corrected_covariance ρ n J φ hJcov
  have hDpow : D ^ r = 1 :=
    RepresentationInnerTransportR14.corrected_pow ρ n J φ hfix hJcov r hJpow
  have hCcov : ∀ g, C.val * ρe g * C.inv = ρe (φ g) := by
    intro g
    apply LinearMap.ext
    intro x
    have ht := originalCorrection_intertwines d ρ Φ i D B hinner F hs.1 hs.2
      φ.toMonoidHom hDcov g (C.inv x)
    change C.val (ρe g (C.inv x)) = ρe (φ g) x
    exact ht.trans (congrArg (ρe (φ g)) (LinearMap.congr_fun C.val_inv x))
  have hCpow : C ^ orderOf φ = 1 := by
    rw [horder]
    exact originalCorrection_pow d ρ Φ i D B hinner F hs.1 hs.2 r hDpow hBpow
  let R := CyclicAutomorphismRepresentationR14.representation φ ρe C hCcov hCpow
  have hirr : Representation.IsIrreducible ρe :=
    SourceHeckeRangeCarrierR14.primitive_range_irreducible d eA ρ α e he
  have hRirr : Representation.IsIrreducible R :=
    @CyclicAutomorphismRepresentationR14.representation_irreducible
      K G W _ _ _ _ φ ρe C hCcov hCpow hirr
  refine ⟨R, hRirr, SourceHeckeRangeCarrierR14.primitive_range_finiteDimensional
    d eA ρ α e he, ?_, ?_, ?_⟩
  · exact CyclicAutomorphismRepresentationR14.representation_inl φ ρe C hCcov hCpow
  · intro x
    have hgen : R (CyclicAutomorphismRepresentationR14.generatorElement φ) = C.val :=
      CyclicAutomorphismRepresentationR14.representation_generator φ ρe C hCcov hCpow
    exact (congrArg (fun y : W => (y : V)) (LinearMap.congr_fun hgen x)).trans
      ((originalCorrection_apply d ρ Φ i D B hinner F hs.1 hs.2 x).trans
        (RepresentationInnerTransportR14.corrected_apply ρ n J _))
  · have hTρ : ∀ g x, T (ρe g x) = ρe g (T x) :=
      semilinearRange_group_return ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSF hSρ
    have hTC : ∀ x, T (C.val x) = (ν' (generator φ) : K) • C.val (T x) := by
      intro x
      have hν := CyclicLiftQuotientR14.transportedLine_generator
        φ L n hL hn r horder hfix hnpow ν
      change T (C.val x) =
        (CyclicLiftQuotientR14.transportedLine φ L n hL hn r horder hfix hnpow ν
          (generator φ) : K) • C.val (T x)
      rw [hν]
      exact originalCorrection_return d ρ Φ i B σ.toRingHom S.toLinearMap hSE hSB
        D hinner F hs.1 hs.2 hSF _
        (RepresentationInnerTransportR14.corrected_semilinear_return
          ρ n J σ.toRingHom S.toLinearMap _ hSρ hSJ) x
    exact CyclicAutomorphismRepresentationR14.representation_semilinear_return
      φ ρe C hCcov hCpow σ T ν' hTρ hTC

end Feit.SourceHeckeSelectedPrimitiveExtensionR15
