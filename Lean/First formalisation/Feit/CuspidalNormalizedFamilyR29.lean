import Feit.CuspidalSignedFrobeniusFamilyR29
import Feit.CuspidalNormalizedLeviPieceR29
import Feit.CuspidalCohomologyScalarNormalizationR29
import Feit.CyclotomicVirtualTraceComparisonInputR29

/-! Normalize every member of the one original signed cohomology family with
the same chosen root. The resulting representations and virtual characters
are selected before any coefficient automorphism is considered. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CuspidalNormalizedFamilyR29
open CuspidalCohomologyScalarNormalizationR29
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {K Ω S H : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [Group S] [Fintype S] [Group H]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  (pi : L →* H) (psi : MulAut H)
  (hpi : ∀ l : L, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = psi (pi l))
  (f : ℕ) (horder : orderOf phi = f) (b q : Kˣ) (theta : H → K)
  (D : CuspidalSignedFrobeniusFamilyR29.Data K H psi f b q theta)
  (p r xi : K) (alpha : Ω) (hp : p ≠ 0) (hr : r ≠ 0) (ha : alpha ≠ 0)
  (halpha : alpha ^ f = algebraMap K Ω xi)
  (hb : (b : K) = xi * r ^ f) (hq : (q : K) = p ^ f)

/-- One formula using the SAME root for all actual integral eigenvalue shifts. -/
def scalar (i : Fin D.count) : Ωˣ :=
  Units.mk0 (algebraMap K Ω r * alpha * (algebraMap K Ω p) ^ D.shift i)
    (normalized_scalar_ne_zero (algebraMap K Ω) p r alpha (D.shift i) hp hr ha)

include halpha hb hq in
theorem scalar_power (i : Fin D.count) :
    scalar psi f b q theta D p r alpha hp hr ha i ^ f =
      Units.map (algebraMap K Ω).toMonoidHom (b * q ^ D.shift i) := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, Units.val_mul,
    Units.val_zpow_eq_zpow_val]
  change (algebraMap K Ω r * alpha * (algebraMap K Ω p) ^ D.shift i) ^ f =
    algebraMap K Ω ((b : K) * (q : K) ^ D.shift i)
  exact normalized_scalar_pow (algebraMap K Ω) p r xi b q alpha f (D.shift i) halpha hb hq

theorem scalar_ratio (i : Fin D.count) (sigma : Ω ≃ₐ[K] Ω) :
    sigma (scalar psi f b q theta D p r alpha hp hr ha i : Ω) /
      (scalar psi f b q theta D p r alpha hp hr ha i : Ω) = sigma alpha / alpha :=
  normalized_scalar_ratio (algebraMap K Ω) p r alpha (D.shift i) hp hr
    sigma.toRingEquiv sigma.commutes

/-- Each actual cohomological representation acts on the original full carrier. -/
def representation (i : Fin D.count) :
    Representation Ω (carrier phi L 1) (Ω ⊗[K] (Fin (D.dimension i) → K)) :=
  CuspidalNormalizedLeviPieceR29.representation phi L hL pi psi hpi
    (D.representation i) (D.inversePullback i) (D.covariance i) (b * q ^ D.shift i)
    (by simpa only [horder] using D.scalarPower i)
    (scalar psi f b q theta D p r alpha hp hr ha i)
    (by simpa only [horder] using
      scalar_power psi f b q theta D p r xi alpha hp hr ha halpha hb hq i)

theorem character_lowerHom (i : Fin D.count) (l : L) :
    (representation phi L hL pi psi hpi f horder b q theta D
      p r xi alpha hp hr ha halpha hb hq i).character (lowerHom phi L 1 l) =
        (D.multiplicity i : Ω) * algebraMap K Ω (theta (pi l)) := by
  rw [representation, CuspidalNormalizedLeviPieceR29.character_lowerHom,
    D.isotypicTrace, map_mul, map_natCast]

theorem character_return (i : Fin D.count) (sigma : Ω ≃ₐ[K] Ω)
    (nu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      carrier phi L 1 ⧸ Subgroup.subgroupOf (lower phi L) (carrier phi L 1) →* Ωˣ)
    (hnu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      (nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1))
        (generator phi L 1)) : Ω) = sigma alpha / alpha)
    (a : carrier phi L 1) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    sigma ((representation phi L hL pi psi hpi f horder b q theta D
      p r xi alpha hp hr ha halpha hb hq i).character a) =
      (nu (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)) a) : Ω) *
        (representation phi L hL pi psi hpi f horder b q theta D
          p r xi alpha hp hr ha halpha hb hq i).character a := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  apply CuspidalNormalizedLeviPieceR29.character_return
  exact hnu.trans (scalar_ratio psi f b q theta D p r alpha hp hr ha i sigma).symm

variable [CharZero Ω]

/-- The one finite family of virtual characters is chosen simultaneously. -/
theorem exists_virtual_family (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input (carrier phi L 1) Ω j) :
    ∃ beta : Fin D.count → VirtualCharacter (carrier phi L 1),
      ∀ i a, j (VirtualCharacter.closureCharacter (beta i) a) =
        (representation phi L hL pi psi hpi f horder b q theta D
          p r xi alpha hp hr ha halpha hb hq i).character a := by
  classical
  have each (i : Fin D.count) : ∃ beta : VirtualCharacter (carrier phi L 1),
      ∀ a, j (VirtualCharacter.closureCharacter beta a) =
        (representation phi L hL pi psi hpi f horder b q theta D
          p r xi alpha hp hr ha halpha hb hq i).character a := by
    let R := representation phi L hL pi psi hpi f horder b q theta D
      p r xi alpha hp hr ha halpha hb hq i
    let e := (Module.finBasis Ω (Ω ⊗[K] (Fin (D.dimension i) → K))).equivFun
    let Rc := e.conjRingEquiv.toMonoidHom.comp R
    obtain ⟨beta, hbeta⟩ := hcompare.2 _ Rc
    refine ⟨beta, fun a => (hbeta a).trans ?_⟩
    change LinearMap.trace Ω _ (e.conj (R a)) = LinearMap.trace Ω _ (R a)
    exact LinearMap.trace_conj' (R a) e
  exact Classical.axiomOfChoice each

end Feit.CuspidalNormalizedFamilyR29
