import Feit.MatrixComponentCorrectionCommutationR15
import Feit.SourceHeckeNestedRangeR15
import Feit.RationalPrimitiveRangeEquivalenceR14
import Feit.CyclicAmbientEquivalenceR14

/-! The actual prescribed extensions on original primitive ranges in the SAME
selected rational component are equivalent. Component-only innerness suffices;
an original rational cross-corner constructs the equivalence, and its literal
value preserves every original semilinear operator fixing the rational action. -/

noncomputable section
namespace Feit.SourceHeckeSelectedCopiesR15

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open MatrixComponentPrimitiveCorrectionR15 MatrixComponentCorrectionCommutationR15
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ) (i : ι)
  (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) *
      (component n ρ (matrixDecomposition n eA ρ α) i M).toLinearMap * ↑D⁻¹ =
      (component n ρ (matrixDecomposition n eA ρ α) i
        ((B : Matrix (n i) (n i) K) * M * (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)
  (ψ : MulAut G)
  (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (ψ g))
  (hDp : D ^ orderOf ψ = 1) (hBp : B ^ orderOf ψ = 1)

local notation "Φ" => matrixDecomposition n eA ρ α
local notation "E" => component n ρ Φ i (1 : Matrix (n i) (n i) K)

section Primitive
variable (e : A) (he : IsPrimitive e) (hi : eA e i ≠ 0)
local notation "hs" => SourceHeckeNestedRangeR15.image_support n eA ρ α e he i hi
local notation "C" => originalCorrection n ρ Φ i D B hinner (image ρ α e) (hs).1 (hs).2
local notation "W" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (image ρ α e))

include hD in
theorem correction_covariance (g : G) :
    let R : Representation K G W := (image ρ α e).range.toRepresentation
    (C).val * R g * (C).inv = R (ψ g) := by
  dsimp only
  apply LinearMap.ext
  intro x
  have ht := originalCorrection_intertwines n ρ Φ i D B hinner
    (image ρ α e) (hs).1 (hs).2 ψ.toMonoidHom hD g ((C).inv x)
  exact ht.trans (congrArg ((image ρ α e).range.toRepresentation (ψ g))
    (LinearMap.congr_fun (C).val_inv x))

/-- Exactly the prescribed constructor on the original primitive range. -/
def extension : Representation K (Ambient ψ) W :=
  representation ψ (image ρ α e).range.toRepresentation C
    (correction_covariance n eA ρ α i D B hinner ψ hD e he hi)
    (originalCorrection_pow n ρ Φ i D B hinner (image ρ α e) (hs).1 (hs).2
      (orderOf ψ) hDp hBp)

theorem extension_inl (g : G) :
    extension n eA ρ α i D B hinner ψ hD hDp hBp e he hi (SemidirectProduct.inl g) =
      (image ρ α e).range.toRepresentation g :=
  representation_inl ψ (image ρ α e).range.toRepresentation C
    (correction_covariance n eA ρ α i D B hinner ψ hD e he hi)
    (originalCorrection_pow n ρ Φ i D B hinner (image ρ α e) (hs).1 (hs).2
      (orderOf ψ) hDp hBp) g

theorem extension_generator_apply (x : W) :
    (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hi (generatorElement ψ) x : V) =
      (D : Module.End K V) (component n ρ Φ i (↑B⁻¹ : Matrix (n i) (n i) K) (x : V)) := by
  have h := representation_generator ψ (image ρ α e).range.toRepresentation C
    (correction_covariance n eA ρ α i D B hinner ψ hD e he hi)
    (originalCorrection_pow n ρ Φ i D B hinner (image ρ α e) (hs).1 (hs).2
      (orderOf ψ) hDp hBp)
  exact (congrArg (fun y : W => (y : V)) (LinearMap.congr_fun h x)).trans
    (originalCorrection_apply n ρ Φ i D B hinner (image ρ α e) (hs).1 (hs).2 x)
end Primitive

/-- A genuine rational cross-corner intertwines the whole SAME-component
extensions and is compatible with the original rationally fixed return map. -/
theorem exists_equivalence (e f : A) (he : IsPrimitive e) (hf : IsPrimitive f)
    (hei : eA e i ≠ 0) (hfi : eA f i ≠ 0) :
    ∃ u : A, f * u * e ≠ 0 ∧
      ∃ q : Representation.Equiv
        (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hei)
        (extension n eA ρ α i D B hinner ψ hD hDp hBp f hf hfi),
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
      t (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hei (SemidirectProduct.inl g) x) =
        extension n eA ρ α i D B hinner ψ hD hDp hBp f hf hfi (SemidirectProduct.inl g) (t x) := by
    intro g x
    rw [extension_inl, extension_inl]
    exact LinearMap.congr_fun (t.isIntertwining' g) x
  have hgen : ∀ x,
      t (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hei (generatorElement ψ) x) =
        extension n eA ρ α i D B hinner ψ hD hDp hBp f hf hfi (generatorElement ψ) (t x) := by
    intro x
    apply Subtype.ext
    have hx : E (x : V) = (x : V) := by
      obtain ⟨z, hz⟩ := x.property
      change image ρ α e z = (x : V) at hz
      have hs := (SourceHeckeNestedRangeR15.image_support n eA ρ α e he i hei).1
      exact (congrArg E hz).symm.trans
        ((congrArg (fun T : Representation.IntertwiningMap ρ ρ => T z) hs).trans hz)
    let xE : LinearMap.range (E).toLinearMap := ⟨(x : V), ⟨(x : V), hx⟩⟩
    have hc := corrected_original_commutes n ρ Φ i D B hinner
      (image ρ α f * image ρ α u) xE
    calc
      (t (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hei (generatorElement ψ) x) : V) =
          image ρ α f (image ρ α u
            (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hei (generatorElement ψ) x : V)) := ht _
      _ = image ρ α f (image ρ α u ((D : Module.End K V)
          (component n ρ Φ i (↑B⁻¹ : Matrix (n i) (n i) K) (x : V)))) :=
        congrArg (fun z : V => image ρ α f (image ρ α u z))
          (extension_generator_apply n eA ρ α i D B hinner ψ hD hDp hBp e he hei x)
      _ = (D : Module.End K V) (component n ρ Φ i (↑B⁻¹ : Matrix (n i) (n i) K)
          (image ρ α f (image ρ α u (x : V)))) := hc.symm
      _ = (D : Module.End K V) (component n ρ Φ i (↑B⁻¹ : Matrix (n i) (n i) K) (t x : V)) :=
        congrArg (fun z : V => (D : Module.End K V)
          (component n ρ Φ i (↑B⁻¹ : Matrix (n i) (n i) K) z)) (ht x).symm
      _ = (extension n eA ρ α i D B hinner ψ hD hDp hBp f hf hfi (generatorElement ψ) (t x) : V) :=
        (extension_generator_apply n eA ρ α i D B hinner ψ hD hDp hBp f hf hfi (t x)).symm
  let q := CyclicAmbientEquivalenceR14.equiv ψ
    (extension n eA ρ α i D B hinner ψ hD hDp hBp e he hei)
    (extension n eA ρ α i D B hinner ψ hD hDp hBp f hf hfi) t.toLinearEquiv hN hgen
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

end Feit.SourceHeckeSelectedCopiesR15
