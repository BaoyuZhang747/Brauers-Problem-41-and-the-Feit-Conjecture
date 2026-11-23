import Feit.SimplePrimitiveRangeEquivalenceR18
import Feit.HeckeBlockRangeCorrectionR14
import Feit.CyclicAmbientEquivalenceR14

/-! A unit commuting with the full actual commutant restricts to every
literal intertwiner range. Its prescribed cyclic extensions on primitive
ranges in the same simple component are equivalent through the same
cross-corner. No splitting or coefficient-fixedness assumption is used. -/

noncomputable section
namespace Feit.CommutantRangeExtensionR18
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeBlockRangeCorrectionR14 PrimitiveIdempotentR2

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V) (C : (Module.End K V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)

def rangeOperator (e : IntertwiningMap rho rho) :
    (Module.End K (LinearMap.range e.toLinearMap))ˣ :=
  rangeUnit e.toLinearMap C (hcomm e)

theorem rangeOperator_apply (e : IntertwiningMap rho rho)
    (x : LinearMap.range e.toLinearMap) :
    ((rangeOperator rho C hcomm e).val x : V) = C.val (x : V) := rfl

variable (psi : MulAut G)
  (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)

include hcov in
theorem range_covariance (e : IntertwiningMap rho rho) (g : G) :
    let R : Representation K G (LinearMap.range e.toLinearMap) := e.range.toRepresentation
    (rangeOperator rho C hcomm e).val * R g *
      (rangeOperator rho C hcomm e).inv = R (psi g) := by
  dsimp only
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change C.val (rho g (C.inv (x : V))) = rho (psi g) (x : V)
  exact LinearMap.congr_fun (hcov g) (x : V)

def extension (e : IntertwiningMap rho rho) :
    Representation K (Ambient psi) (LinearMap.range e.toLinearMap) :=
  representation psi e.range.toRepresentation (rangeOperator rho C hcomm e)
    (range_covariance rho C hcomm psi hcov e)
    (rangeUnit_pow e.toLinearMap C (hcomm e) (orderOf psi) hpow)

theorem extension_inl (e : IntertwiningMap rho rho) (g : G) :
    extension rho C hcomm psi hcov hpow e (SemidirectProduct.inl g) =
      e.range.toRepresentation g :=
  representation_inl psi e.range.toRepresentation (rangeOperator rho C hcomm e)
    (range_covariance rho C hcomm psi hcov e)
    (rangeUnit_pow e.toLinearMap C (hcomm e) (orderOf psi) hpow) g

theorem extension_generator_apply (e : IntertwiningMap rho rho)
    (x : LinearMap.range e.toLinearMap) :
    (extension rho C hcomm psi hcov hpow e (generatorElement psi) x : V) =
      C.val (x : V) := by
  have h := representation_generator psi e.range.toRepresentation
    (rangeOperator rho C hcomm e) (range_covariance rho C hcomm psi hcov e)
    (rangeUnit_pow e.toLinearMap C (hcomm e) (orderOf psi) hpow)
  exact congrArg (fun y : LinearMap.range e.toLinearMap => (y : V))
    (LinearMap.congr_fun h x)

theorem extension_irreducible (e : IntertwiningMap rho rho)
    [Representation.IsIrreducible e.range.toRepresentation] :
    Representation.IsIrreducible (extension rho C hcomm psi hcov hpow e) :=
  representation_irreducible psi e.range.toRepresentation
    (rangeOperator rho C hcomm e) (range_covariance rho C hcomm psi hcov e)
    (rangeUnit_pow e.toLinearMap C (hcomm e) (orderOf psi) hpow)

variable {A : Type*} [Ring A] [Finite G] [NeZero (Nat.card G : K)]
  (Phi : A ≃+* IntertwiningMap rho rho)

theorem primitive_extension_irreducible (e : A) (he : IsPrimitive e) :
    Representation.IsIrreducible
      (extension rho C hcomm psi hcov hpow (Phi e)) := by
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv rho Phi e he
  exact extension_irreducible rho C hcomm psi hcov hpow (Phi e)

variable [IsSimpleRing A]

theorem exists_copy_equivalence (e f : A) (he : IsPrimitive e) (hf : IsPrimitive f) :
    ∃ u : A, f * u * e ≠ 0 ∧
      ∃ q : Representation.Equiv
        (extension rho C hcomm psi hcov hpow (Phi e))
        (extension rho C hcomm psi hcov hpow (Phi f)),
        ∀ x, (q x : V) = Phi f (Phi u (x : V)) := by
  obtain ⟨u, hu, t, ht⟩ :=
    SimplePrimitiveRangeEquivalenceR18.exists_range_equiv rho Phi e f he hf
  have hN : ∀ g x,
      t (extension rho C hcomm psi hcov hpow (Phi e) (SemidirectProduct.inl g) x) =
        extension rho C hcomm psi hcov hpow (Phi f) (SemidirectProduct.inl g) (t x) := by
    intro g x
    rw [extension_inl, extension_inl]
    exact LinearMap.congr_fun (t.isIntertwining' g) x
  have hgen : ∀ x,
      t (extension rho C hcomm psi hcov hpow (Phi e) (generatorElement psi) x) =
        extension rho C hcomm psi hcov hpow (Phi f) (generatorElement psi) (t x) := by
    intro x
    apply Subtype.ext
    have hc := LinearMap.congr_fun (hcomm (Phi f * Phi u)).eq (x : V)
    change C.val (Phi f (Phi u (x : V))) = Phi f (Phi u (C.val (x : V))) at hc
    calc
      _ = Phi f (Phi u
          (extension rho C hcomm psi hcov hpow (Phi e) (generatorElement psi) x : V)) := ht _
      _ = Phi f (Phi u (C.val (x : V))) :=
        congrArg (fun y : V => Phi f (Phi u y))
          (extension_generator_apply rho C hcomm psi hcov hpow (Phi e) x)
      _ = C.val (Phi f (Phi u (x : V))) := hc.symm
      _ = C.val (t x : V) := congrArg C.val (ht x).symm
      _ = _ := (extension_generator_apply rho C hcomm psi hcov hpow (Phi f) (t x)).symm
  let q := CyclicAmbientEquivalenceR14.equiv psi
    (extension rho C hcomm psi hcov hpow (Phi e))
    (extension rho C hcomm psi hcov hpow (Phi f)) t.toLinearEquiv hN hgen
  exact ⟨u, hu, q, fun x => ht x⟩

end Feit.CommutantRangeExtensionR18
