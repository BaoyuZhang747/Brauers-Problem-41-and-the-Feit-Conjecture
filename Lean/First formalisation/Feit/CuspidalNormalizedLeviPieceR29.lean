import Feit.CyclicLeviPrescribedRepresentationR29
import Feit.ScalarNormalizedBaseChangeR29
import Feit.SemilinearCharacterTransportR22

/-! One literal scalar-Frobenius cohomology factor, inflated along the original
Levi quotient and normalized on the original cyclic Levi carrier. The local
coefficient action and its trace return are derived from tensor extension. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CuspidalNormalizedLeviPieceR29
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
open ScalarNormalizedBaseChangeR29

variable {K Ω S H V : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [Group S] [Fintype S] [Group H] [AddCommGroup V] [Module K V]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  (pi : L →* H) (psi : MulAut H)
  (hpi : ∀ l : L, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = psi (pi l))
  (rho : Representation K H V) (T : (Module.End K V)ˣ)
  (hT : ∀ h, T.val * rho h * T.inv = rho (psi h))
  (mu : Kˣ) (hperiod : T ^ orderOf phi = ModularCyclicExtension.scalarUnit mu⁻¹)
  (c : Ωˣ) (hc : c ^ orderOf phi = Units.map (algebraMap K Ω).toMonoidHom mu)

include hpi hT in
theorem inflated_covariance (l : L) :
    T.val * (rho.comp pi) l * T.inv =
      (rho.comp pi) (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
  change T.val * rho (pi l) * T.inv = rho (pi _)
  rw [hpi]
  exact hT (pi l)

/-- The representation is fixed before any local coefficient automorphism. -/
def representation : Representation Ω (carrier phi L 1) (Ω ⊗[K] V) :=
  CyclicLeviPrescribedRepresentationR29.representation phi L hL
    (IntegralReduction.baseChange (k := Ω) (rho.comp pi)) (normalized c T)
    (normalized_covariance (rho.comp pi) (lowerAction phi L 1 hL (Subgroup.one_mem _)) c T
      (inflated_covariance phi L hL pi psi hpi rho T hT))
    (normalized_period c T mu (orderOf phi) hperiod hc)

theorem representation_lowerHom (l : L) :
    representation phi L hL pi psi hpi rho T hT mu hperiod c hc (lowerHom phi L 1 l) =
      (rho (pi l)).baseChange Ω :=
  CyclicLeviPrescribedRepresentationR29.representation_lowerHom _ _ _ _ _ _ _ l

theorem representation_generator :
    representation phi L hL pi psi hpi rho T hT mu hperiod c hc (generator phi L 1) =
      (normalized c T).val :=
  CyclicLeviPrescribedRepresentationR29.representation_generator _ _ _ _ _ _ _

variable [FiniteDimensional K V]

theorem character_lowerHom (l : L) :
    (representation phi L hL pi psi hpi rho T hT mu hperiod c hc).character
      (lowerHom phi L 1 l) = algebraMap K Ω (rho.character (pi l)) := by
  change LinearMap.trace Ω _ (representation phi L hL pi psi hpi rho T hT mu hperiod c hc
    (lowerHom phi L 1 l)) = _
  rw [representation_lowerHom, LinearMap.trace_baseChange]
  rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- A quotient line with the actual scalar ratio propagates to every element. -/
theorem coefficient_return (sigma : Ω ≃ₐ[K] Ω)
    (nu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      carrier phi L 1 ⧸ Subgroup.subgroupOf (lower phi L) (carrier phi L 1) →* Ωˣ)
    (hnu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      (nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1))
        (generator phi L 1)) : Ω) = sigma (c : Ω) / (c : Ω))
    (a : carrier phi L 1) (x : Ω ⊗[K] V) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    coefficientEquiv sigma (representation phi L hL pi psi hpi rho T hT mu hperiod c hc a x) =
      (nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)) a) : Ω) •
        representation phi L hL pi psi hpi rho T hT mu hperiod c hc a (coefficientEquiv sigma x) := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  refine CyclicLeviPrescribedRepresentationR29.representation_semilinear_return
    phi L hL (IntegralReduction.baseChange (k := Ω) (rho.comp pi)) (normalized c T)
    (normalized_covariance (rho.comp pi) (lowerAction phi L 1 hL (Subgroup.one_mem _)) c T
      (inflated_covariance phi L hL pi psi hpi rho T hT))
    (normalized_period c T mu (orderOf phi) hperiod hc) sigma.toRingEquiv
    (coefficientEquiv sigma) nu ?_ ?_ a x
  · intro l y
    exact coefficientEquiv_representation sigma (rho.comp pi) l y
  · intro y
    rw [hnu]
    exact coefficientEquiv_normalized sigma c T y

theorem character_return (sigma : Ω ≃ₐ[K] Ω)
    (nu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      carrier phi L 1 ⧸ Subgroup.subgroupOf (lower phi L) (carrier phi L 1) →* Ωˣ)
    (hnu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      (nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1))
        (generator phi L 1)) : Ω) = sigma (c : Ω) / (c : Ω))
    (a : carrier phi L 1) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    sigma ((representation phi L hL pi psi hpi rho T hT mu hperiod c hc).character a) =
      (nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)) a) : Ω) *
        (representation phi L hL pi psi hpi rho T hT mu hperiod c hc).character a := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  let R := representation phi L hL pi psi hpi rho T hT mu hperiod c hc
  let z : Ω := nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)) a)
  have ht := SemilinearCharacterTransportR22.trace_transport sigma.toRingEquiv
    (coefficientEquiv (V := V) sigma) (R a) (z • R a)
    (coefficient_return phi L hL pi psi hpi rho T hT mu hperiod c hc sigma nu hnu a)
  change sigma.toRingEquiv (LinearMap.trace Ω _ (R a)) = z * LinearMap.trace Ω _ (R a)
  rw [← ht, map_smul, smul_eq_mul]

end Feit.CuspidalNormalizedLeviPieceR29
