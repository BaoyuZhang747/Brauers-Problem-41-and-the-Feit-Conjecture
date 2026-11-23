import Feit.HeckeTwoCellScalarR16
import Feit.CommutantRangeExtensionR18

/-!
The original implication used in e6:involution, Steps 2 and 3: preserving
the supported simple Hecke lines with their unchanged nonzero, nonunit
parameters forces pointwise fixation of the FULL commutant, and hence gives
the prescribed cyclic extension on each literal primitive range.

This reuses the proved two-cell scalar comparison and primitive-range
extension. The actual rational Hecke presentation, support-line preservation,
field-operator covariance and period remain explicit model inputs. In
particular, neither full-commutant fixation nor an extension of the desired
constituent is an input. This file does not assert the whole E6 family.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6InvolutionHeckeFixedRangesR43

section Fixation
variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]
  (M : CoxeterMatrix I) (q : I → K)
  (H : CoxeterHeckePresentationR2.Algebra K M q →ₐ[K] A)
  (hH : Function.Surjective H) (f : A →ₐ[K] A)
  (hind : ∀ i, LinearIndependent K
    ![H (CoxeterHeckePresentationR2.generator K M q i), (1 : A)])
  (hq : ∀ i, q i ≠ 0) (hq1 : ∀ i, q i ≠ 1)
  (hline : ∀ i, ∃ c : K,
    f (H (CoxeterHeckePresentationR2.generator K M q i)) =
      c • H (CoxeterHeckePresentationR2.generator K M q i))

include M q H hH hind hq hq1 hline in
/-- The pointwise fixed full commutant is derived from its supported simple
lines. Surjectivity here means the actual full endomorphism algebra, not an
unspecified proper Hecke subalgebra. -/
theorem all_fixed (a : A) : f a = a := by
  have hgen (i : I) :
      f (H (CoxeterHeckePresentationR2.generator K M q i)) =
        H (CoxeterHeckePresentationR2.generator K M q i) := by
    have hs :
        CoxeterHeckePresentationR2.generator K M q i *
            CoxeterHeckePresentationR2.generator K M q i =
          (q i - 1) • CoxeterHeckePresentationR2.generator K M q i +
            q i • (1 : CoxeterHeckePresentationR2.Algebra K M q) := by
      simpa only [_root_.Algebra.smul_def, map_sub, map_one, mul_one] using
        CoxeterHeckePresentationR2.generator_sq K M q i
    have ht :
        H (CoxeterHeckePresentationR2.generator K M q i) *
            H (CoxeterHeckePresentationR2.generator K M q i) =
          (q i - 1) • H (CoxeterHeckePresentationR2.generator K M q i) +
            q i • (1 : A) := by
      simpa only [map_mul, map_add, map_smul, map_one] using congrArg H hs
    exact HeckeTwoCellScalarR16.transported_eq f _ _ (hind i) (q i)
      (hq i) (hq1 i) ht ht (hline i)
  have hh : f.comp H = H :=
    CoxeterHeckePresentationR2.hom_ext K M q hgen
  obtain ⟨x, rfl⟩ := hH a
  exact DFunLike.congr_fun hh x

end Fixation

section Ranges
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K G V I A : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [Ring A] [Algebra K A]
  (rho : Representation K G V) (J : A ≃ₐ[K] IntertwiningMap rho rho)
  (M : CoxeterMatrix I) (q : I → K)
  (H : CoxeterHeckePresentationR2.Algebra K M q →ₐ[K] A)
  (hH : Function.Surjective H) (f : A →ₐ[K] A)
  (hind : ∀ i, LinearIndependent K
    ![H (CoxeterHeckePresentationR2.generator K M q i), (1 : A)])
  (hq : ∀ i, q i ≠ 0) (hq1 : ∀ i, q i ≠ 1)
  (hline : ∀ i, ∃ c : K,
    f (H (CoxeterHeckePresentationR2.generator K M q i)) =
      c • H (CoxeterHeckePresentationR2.generator K M q i))
  (C : (Module.End K V)ˣ)
  (hconj : ∀ a : A, (J (f a)).toLinearMap = C.val * (J a).toLinearMap * C.inv)

include J M q H hH f hind hq hq1 hline hconj in
/-- The same original field operator commutes with every intertwiner.
The supplied algebra equivalence identifies the actual full commutant.
Its domain carries the ring structure and the selected primitive idempotent. -/
theorem commutes (a : IntertwiningMap rho rho) :
    Commute C.val a.toLinearMap := by
  obtain ⟨b, rfl⟩ := J.surjective a
  have h := hconj b
  rw [all_fixed M q H hH f hind hq hq1 hline b] at h
  have hh := congrArg (fun t : Module.End K V => t * C.val) h
  change C.val * (J b).toLinearMap = (J b).toLinearMap * C.val
  have hci : C.inv * C.val = (1 : Module.End K V) := C.inv_val
  simpa only [mul_assoc, hci, mul_one] using hh.symm

variable (psi : MulAut G)
  (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)

/-- The cyclic action restricts to the same literal range; no independently
chosen model or constituent extension enters the construction. -/
def extension (e : A) :
    Representation K (Ambient psi) (LinearMap.range (J e).toLinearMap) :=
  CommutantRangeExtensionR18.extension rho C
    (commutes rho J M q H hH f hind hq hq1 hline C hconj)
    psi hcov hpow (J e)

theorem extension_inl (e : A) (g : G) :
    extension rho J M q H hH f hind hq hq1 hline C hconj psi hcov hpow e
      (SemidirectProduct.inl g) = (J e).range.toRepresentation g :=
  CommutantRangeExtensionR18.extension_inl rho C
    (commutes rho J M q H hH f hind hq hq1 hline C hconj)
    psi hcov hpow (J e) g

theorem extension_generator_apply (e : A)
    (x : LinearMap.range (J e).toLinearMap) :
    (extension rho J M q H hH f hind hq hq1 hline C hconj psi hcov hpow e
      (generatorElement psi) x : V) = C.val (x : V) :=
  CommutantRangeExtensionR18.extension_generator_apply rho C
    (commutes rho J M q H hH f hind hq hq1 hline C hconj)
    psi hcov hpow (J e) x

/-- A primitive range gives an irreducible extension from the derived full
commutant fixation. The primitive idempotent and ambient operator are unchanged. -/
theorem primitive_extension_irreducible [Finite G] [NeZero (Nat.card G : K)]
    (e : A) (he : PrimitiveIdempotentR2.IsPrimitive e) :
    Representation.IsIrreducible
      (extension rho J M q H hH f hind hq hq1 hline C hconj psi hcov hpow e) := by
  exact CommutantRangeExtensionR18.primitive_extension_irreducible rho C
    (commutes rho J M q H hH f hind hq hq1 hline C hconj)
    psi hcov hpow J.toRingEquiv e he

end Ranges
end Feit.E6InvolutionHeckeFixedRangesR43
