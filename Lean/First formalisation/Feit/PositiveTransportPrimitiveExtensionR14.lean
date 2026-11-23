import Feit.RepresentationInnerTransportR14
import Feit.SourceHeckeRangeCarrierR14
import Feit.HeckeBlockRangeCorrectionR14
import Feit.CyclicAutomorphismRepresentationR14
import Feit.CyclicLiftQuotientR14

/-! Construct the prescribed extension of the original primitive range.
The carrier V is the selected block, on which B is an actual unit. Original
gallery/J equations and the actual split Hecke action remain intermediate
data; no unit on a larger induced space or desired extension is assumed. -/

noncomputable section
namespace Feit.PositiveTransportPrimitiveExtensionR14

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open HeckeBlockCorrectionR14 HeckeBlockRangeCorrectionR14
open CyclicAutomorphismAmbient CyclicLiftGeometryR14

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (d : ι → Type*)
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) d)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (e : A) (he : IsPrimitive e)
  (φ : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map φ.toMonoidHom = L) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (r : ℕ) (horder : orderOf φ = r) (hfix : φ n = n) (hnpow : n ^ r ∈ L)
  (J : (Module.End K V)ˣ)
  (hJcov : ∀ g, (J : Module.End K V) * ρ g * ↑J⁻¹ = ρ (n * φ g * n⁻¹))
  (hJpow : (J : Module.End K V) ^ r = ρ (n ^ r))
  (B : (K ⊗[ℚ] A)ˣ) (hBpow : B ^ r = 1)

local notation "D" => RepresentationInnerTransportR14.corrected ρ n J
local notation "E" => SourceHeckeCornerR2.image ρ α e
local notation "W" => LinearMap.range
  (Representation.IntertwiningMap.toLinearMap (SourceHeckeCornerR2.image ρ α e))

variable (hinner : ∀ a : K ⊗[ℚ] A,
    (RepresentationInnerTransportR14.corrected ρ n J : Module.End K V) *
      actionMap ρ α.toAlgHom a * ↑(RepresentationInnerTransportR14.corrected ρ n J)⁻¹ =
      (actingUnit ρ α.toAlgHom B : Module.End K V) * actionMap ρ α.toAlgHom a *
        ↑(actingUnit ρ α.toAlgHom B)⁻¹)

local notation "C" => correctedRange ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e)

variable (σ : K ≃+* K)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V)
  (hSρ : ∀ g x, S (ρ g x) = ρ g (S x))
  (hSE : ∀ x, S ((SourceHeckeCornerR2.image ρ α e).toLinearMap x) =
    (SourceHeckeCornerR2.image ρ α e).toLinearMap (S x))
  (hSB : ∀ x, S ((actingUnit ρ α.toAlgHom B : Module.End K V) x) =
    (actingUnit ρ α.toAlgHom B : Module.End K V) (S x))

include d eA he horder hfix hJcov hJpow hBpow hSρ hSB

/-- The same primitive carrier, original generator product and original source
quotient line determine one actual irreducible extension with the same return. -/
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
    let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSE
    ∃ R : Representation K (Ambient φ) W,
      Representation.IsIrreducible R ∧ FiniteDimensional K W ∧
      (∀ g, R (SemidirectProduct.inl g) = (E).range.toRepresentation g) ∧
      R (CyclicAutomorphismRepresentationR14.generatorElement φ) = (C).val ∧
      (∀ x : W,
        (R (CyclicAutomorphismRepresentationR14.generatorElement φ) x : V) =
          ρ n⁻¹ ((J : Module.End K V)
            ((↑(actingUnit ρ α.toAlgHom B)⁻¹ : Module.End K V) (x : V)))) ∧
      (∀ a x, T (R a x) = (ν' (QuotientGroup.mk' (normal φ) a) : K) • R a (T x)) := by
  letI : ((lower φ L).subgroupOf (CyclicLiftQuotientR14.carrier φ L n)).Normal :=
    NormalizerCyclicQuotientR14.normal_in_carrier (lower φ L) (lift φ n)
      (lift_normalizes φ L n hL hn)
  intro ν hSJ
  dsimp only
  let ν' := CyclicLiftQuotientR14.transportedLine φ L n hL hn r horder hfix hnpow ν
  let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSE
  let ρe : Representation K G W := (E).range.toRepresentation
  have hDcov := RepresentationInnerTransportR14.corrected_covariance ρ n J φ hJcov
  have hDpow : D ^ r = 1 :=
    RepresentationInnerTransportR14.corrected_pow ρ n J φ hfix hJcov r hJpow
  have hCcov := correctedRange_covariance ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) φ.toMonoidHom hDcov
  have hCpow : C ^ orderOf φ = 1 := by
    rw [horder]
    exact correctedRange_pow ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) r hDpow hBpow
  let R := CyclicAutomorphismRepresentationR14.representation φ ρe C hCcov hCpow
  have hirr : Representation.IsIrreducible ρe :=
    SourceHeckeRangeCarrierR14.primitive_range_irreducible d eA ρ α e he
  have hRirr : Representation.IsIrreducible R :=
    @CyclicAutomorphismRepresentationR14.representation_irreducible
      K G W _ _ _ _ φ ρe C hCcov hCpow hirr
  refine ⟨R, hRirr, SourceHeckeRangeCarrierR14.primitive_range_finiteDimensional
    d eA ρ α e he, ?_, ?_, ?_, ?_⟩
  · exact CyclicAutomorphismRepresentationR14.representation_inl φ ρe C hCcov hCpow
  · exact CyclicAutomorphismRepresentationR14.representation_generator φ ρe C hCcov hCpow
  · intro x
    have hgen : R (CyclicAutomorphismRepresentationR14.generatorElement φ) = (C).val :=
      CyclicAutomorphismRepresentationR14.representation_generator φ ρe C hCcov hCpow
    exact (congrArg (fun y : W => (y : V)) (LinearMap.congr_fun hgen x)).trans
      ((correctedRange_apply ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) x).trans
        ((HeckeBlockCorrectionR14.corrected_apply ρ α.toAlgHom D B (x : V)).trans
          (RepresentationInnerTransportR14.corrected_apply ρ n J _)))
  · have hTρ : ∀ g x, T (ρe g x) = ρe g (T x) :=
      semilinearRange_group_return ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSE hSρ
    have hTC : ∀ x, T ((C).val x) = (ν' (generator φ) : K) • (C).val (T x) := by
      intro x
      have hν := CyclicLiftQuotientR14.transportedLine_generator
        φ L n hL hn r horder hfix hnpow ν
      change T ((C).val x) =
        (CyclicLiftQuotientR14.transportedLine φ L n hL hn r horder hfix hnpow ν
          (generator φ) : K) • (C).val (T x)
      rw [hν]
      exact correctedRange_semilinear_return ρ α.toAlgHom D B hinner
        (1 ⊗ₜ[ℚ] e) σ S hSE _
        (RepresentationInnerTransportR14.corrected_semilinear_return
          ρ n J σ.toRingHom S.toLinearMap _ hSρ hSJ) hSB x
    exact CyclicAutomorphismRepresentationR14.representation_semilinear_return
      φ ρe C hCcov hCpow σ T ν' hTρ hTC

end Feit.PositiveTransportPrimitiveExtensionR14
