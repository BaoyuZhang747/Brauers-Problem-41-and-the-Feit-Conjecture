import Feit.RationalPrimitiveRangeEquivalenceR14
import Feit.CyclicAmbientEquivalenceR14
import Feit.HeckeBlockRangeCorrectionR14

/-! All primitive copies in the same original rational component carry
equivalent prescribed cyclic extensions. The map is constructed from an
actual rational cross-corner and intertwines the SAME D*B^-1 generator.
An original semilinear operator fixing the rational action restricts compatibly;
thus the original scalar return can be transported without a new cochain. -/

noncomputable section
namespace Feit.PrimitiveCorrectedCopiesR14

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open SourceHeckeCornerR2 HeckeBlockCorrectionR14 HeckeBlockRangeCorrectionR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K A G V : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (φ : MulAut G) (D : (Module.End K V)ˣ) (B : (K ⊗[ℚ] A)ˣ)
  (hinner : ∀ a : K ⊗[ℚ] A,
    (D : Module.End K V) * actionMap ρ α.toAlgHom a * ↑D⁻¹ =
      (actingUnit ρ α.toAlgHom B : Module.End K V) * actionMap ρ α.toAlgHom a *
        ↑(actingUnit ρ α.toAlgHom B)⁻¹)
  (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (φ g))
  (hDp : D ^ orderOf φ = 1) (hBp : B ^ orderOf φ = 1)

/-- This is the same concrete constructor used for each selected primitive
range; no second generator or extension is chosen. -/
def extension (e : A) :
    Representation K (Ambient φ) (LinearMap.range (image ρ α e).toLinearMap) := by
  let C := correctedRange ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e)
  have hc := correctedRange_covariance ρ α.toAlgHom D B hinner
    (1 ⊗ₜ[ℚ] e) φ.toMonoidHom hD
  have hp := correctedRange_pow ρ α.toAlgHom D B hinner
    (1 ⊗ₜ[ℚ] e) (orderOf φ) hDp hBp
  exact representation φ (image ρ α e).range.toRepresentation C hc hp

theorem extension_inl (e : A) (g : G) :
    extension ρ α φ D B hinner hD hDp hBp e (SemidirectProduct.inl g) =
      (image ρ α e).range.toRepresentation g :=
  representation_inl φ (image ρ α e).range.toRepresentation
    (correctedRange ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e))
    (correctedRange_covariance ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) φ.toMonoidHom hD)
    (correctedRange_pow ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) (orderOf φ) hDp hBp) g

theorem extension_generator_apply (e : A)
    (x : LinearMap.range (image ρ α e).toLinearMap) :
    (extension ρ α φ D B hinner hD hDp hBp e (generatorElement φ) x : V) =
      (corrected ρ α.toAlgHom D B : Module.End K V) (x : V) := by
  have h := representation_generator φ (image ρ α e).range.toRepresentation
    (correctedRange ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e))
    (correctedRange_covariance ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) φ.toMonoidHom hD)
    (correctedRange_pow ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) (orderOf φ) hDp hBp)
  exact (congrArg (fun y : LinearMap.range (image ρ α e).toLinearMap => (y : V))
    (LinearMap.congr_fun h x)).trans
      (correctedRange_apply ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] e) x)

variable {ι : Type*} [Finite G] [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)

/-- The original rational cross-corner intertwines both whole constructed
extensions, including the same corrected generator and coefficient operators. -/
theorem exists_equivalence (e f : A) (he : IsPrimitive e) (hf : IsPrimitive f)
    (i : ι) (hei : eA e i ≠ 0) (hfi : eA f i ≠ 0) :
    ∃ u : A, f * u * e ≠ 0 ∧
      ∃ q : Representation.Equiv
        (extension ρ α φ D B hinner hD hDp hBp e)
        (extension ρ α φ D B hinner hD hDp hBp f),
        (∀ x, (q x : V) = image ρ α f (image ρ α u (x : V))) ∧
        (∀ (σ : K →+* K) (S : V →ₛₗ[σ] V)
          (hS : ∀ a x, S (image ρ α a x) = image ρ α a (S x))
          (x : LinearMap.range (image ρ α e).toLinearMap),
          q (SemilinearRangeRestrictionR2.restrict (image ρ α e).toLinearMap S
            (fun z => (hS e z).symm) x) =
          SemilinearRangeRestrictionR2.restrict (image ρ α f).toLinearMap S
            (fun z => (hS f z).symm) (q x)) := by
  obtain ⟨u, hu, t, ht⟩ :=
    RationalPrimitiveRangeEquivalenceR14.exists_range_equiv n eA ρ α e f he hf i hei hfi
  have hN : ∀ g x,
      t (extension ρ α φ D B hinner hD hDp hBp e (SemidirectProduct.inl g) x) =
        extension ρ α φ D B hinner hD hDp hBp f (SemidirectProduct.inl g) (t x) := by
    intro g x
    rw [extension_inl, extension_inl]
    exact LinearMap.congr_fun (t.isIntertwining' g) x
  have hgen : ∀ x,
      t (extension ρ α φ D B hinner hD hDp hBp e (generatorElement φ) x) =
        extension ρ α φ D B hinner hD hDp hBp f (generatorElement φ) (t x) := by
    intro x
    apply Subtype.ext
    have hc (a : A) (z : V) :
        (corrected ρ α.toAlgHom D B : Module.End K V) (image ρ α a z) =
          image ρ α a ((corrected ρ α.toAlgHom D B : Module.End K V) z) :=
      LinearMap.congr_fun (corrected_commutes ρ α.toAlgHom D B hinner (1 ⊗ₜ[ℚ] a)).eq z
    calc
      (t (extension ρ α φ D B hinner hD hDp hBp e (generatorElement φ) x) : V) =
          image ρ α f (image ρ α u
            (extension ρ α φ D B hinner hD hDp hBp e (generatorElement φ) x : V)) := ht _
      _ = image ρ α f (image ρ α u
          ((corrected ρ α.toAlgHom D B : Module.End K V) (x : V))) :=
        congrArg (fun z : V => image ρ α f (image ρ α u z))
          (extension_generator_apply ρ α φ D B hinner hD hDp hBp e x)
      _ = (corrected ρ α.toAlgHom D B : Module.End K V)
          (image ρ α f (image ρ α u (x : V))) :=
        ((hc f (image ρ α u (x : V))).trans
          (congrArg (fun z : V => image ρ α f z) (hc u (x : V)))).symm
      _ = (corrected ρ α.toAlgHom D B : Module.End K V) (t x : V) :=
        congrArg (fun z : V => (corrected ρ α.toAlgHom D B : Module.End K V) z) (ht x).symm
      _ = (extension ρ α φ D B hinner hD hDp hBp f (generatorElement φ) (t x) : V) :=
        (extension_generator_apply ρ α φ D B hinner hD hDp hBp f (t x)).symm
  let q := CyclicAmbientEquivalenceR14.equiv φ
    (extension ρ α φ D B hinner hD hDp hBp e)
    (extension ρ α φ D B hinner hD hDp hBp f) t.toLinearEquiv hN hgen
  have hq (x : LinearMap.range (image ρ α e).toLinearMap) :
      (q x : V) = image ρ α f (image ρ α u (x : V)) := ht x
  refine ⟨u, hu, q, hq, ?_⟩
  intro σ S hS x
  apply Subtype.ext
  change (q (SemilinearRangeRestrictionR2.restrict (image ρ α e).toLinearMap S
      (fun z => (hS e z).symm) x) : V) = S (q x : V)
  rw [hq, hq]
  change image ρ α f (image ρ α u (S (x : V))) =
    S (image ρ α f (image ρ α u (x : V)))
  rw [hS, hS]

end Feit.PrimitiveCorrectedCopiesR14
