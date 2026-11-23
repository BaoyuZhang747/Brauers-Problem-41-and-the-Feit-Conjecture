import Feit.OddDOriginalEnrichedActionR55
import Feit.OddDOriginalLiteralMultiplicityR55

/-! The actual rational-centralizer coordinates of the SAME literal
rho|N U/theta projector. Here H is the original rational centralizer,
phi is its actual injective map into G, and B0 is its original subgroup.
The equality of its image with B p0 constructs the subgroup equivalence;
the retained originalAction restriction and pairing_comp_equiv construct
the occurring-character coordinates. Actual conjugation then derives the
inverse-left-action transport required by the retained enriched-orbit join.
Base-pair population, the original centralizer model/image equality and
Clifford/scalar/index/Taylor data remain INTERNAL. No transitivity, count,
coordinate equivalence or character covariance outcome is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRationalCoordinatesR55
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55

variable {G H Pair : Type} [Group G] [Finite G] [Group H]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  (p0 : Pair) (phi : H →* G) (hphi : Function.Injective phi)
  (B0 : Subgroup H)
  (himage : B0.map phi = (B p0).map N.subtype)

/-- The actual two subgroup images, not a freely supplied equivalence. -/
def subgroupEquiv : B0 ≃* B p0 :=
  ((B0.equivMapOfInjective phi hphi).trans (MulEquiv.subgroupCongr himage)).trans
    ((B p0).equivMapOfInjective N.subtype Subtype.coe_injective).symm

/-- The constructed equivalence is the literal original inclusion in G. -/
theorem subgroupEquiv_val (b : B0) :
    ((subgroupEquiv N B p0 phi hphi B0 himage b : N) : G) = phi (b : H) := by
  let e := (B p0).equivMapOfInjective N.subtype Subtype.coe_injective
  let c : (B p0).map N.subtype :=
    MulEquiv.subgroupCongr himage (B0.equivMapOfInjective phi hphi b)
  change (e (e.symm c) : G) = phi (b : H)
  rw [e.apply_symm_apply]
  rfl

variable (a : H →* MulAut (U p0))
  (hlabel : ∀ h u, theta p0 (a h u) = theta p0 u)
  (hconj : ∀ h (u : U p0),
    phi h * ((u : N) : G) * (phi h)⁻¹ = (((a h u : U p0) : N) : G))
  (hJbase : ∀ b : B p0, inclusion (U p0) (theta p0) (j p0 b) = (b : N))

include hJbase in
/-- Restrict the constructed rational-centralizer action to the SAME
projector representation through its actual subgroup equivalence. -/
theorem original_restrict :
    (OddDOriginalLiteralMultiplicityR55.originalAction N rho (U p0) (theta p0)
      phi a hlabel hconj).comp B0.subtype =
    ((representation (rho.realization.representation.comp N.subtype)
      (U p0) (theta p0)).comp (j p0)).comp
        (subgroupEquiv N B p0 phi hphi B0 himage).toMonoidHom := by
  exact OddDOriginalLiteralMultiplicityR55.originalAction_restrict
    N rho (U p0) (theta p0) phi a hlabel hconj B0
    ((j p0).comp (subgroupEquiv N B p0 phi hphi B0 himage).toMonoidHom) (by
      intro b
      change phi (b : H) =
        ((inclusion (U p0) (theta p0)
          (j p0 (subgroupEquiv N B p0 phi hphi B0 himage b)) : N) : G)
      rw [hJbase]
      exact (subgroupEquiv_val N B p0 phi hphi B0 himage b).symm)

variable [Finite B0]

include hJbase in
/-- Occurrence is preserved by the actual subgroup coordinates on this
literal projector; both arguments of the pairing are transported. -/
theorem occurrence_pairing (eta : Irr (B p0)) :
    characterInnerProduct
      (VirtualFiberProduct.pullbackIrr
        (subgroupEquiv N B p0 phi hphi B0 himage) eta : B0 → ℂ)
      (Representation.character
        ((OddDOriginalLiteralMultiplicityR55.originalAction N rho (U p0) (theta p0)
          phi a hlabel hconj).comp B0.subtype)) =
    characterInnerProduct (eta : B p0 → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype)
          (U p0) (theta p0)).comp (j p0))) := by
  rw [original_restrict N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase]
  have he : (VirtualFiberProduct.pullbackIrr
      (subgroupEquiv N B p0 phi hphi B0 himage) eta : B0 → ℂ) =
      fun b => eta (subgroupEquiv N B p0 phi hphi B0 himage b) := by
    funext b
    exact VirtualFiberProduct.pullbackIrr_apply _ _ _
  rw [he]
  exact VirtualFiberProduct.pairing_comp_equiv
    (subgroupEquiv N B p0 phi hphi B0 himage) (eta : B p0 → ℂ)
    (Representation.character
      ((representation (rho.realization.representation.comp N.subtype)
        (U p0) (theta p0)).comp (j p0)))

/-- The occurring characters of the SAME original rational-centralizer
restriction, with no assumed occurrence bijection. -/
def occurringEquiv : Occurring N rho U B theta j p0 ≃
    {eta : Irr B0 // characterInnerProduct (eta : B0 → ℂ)
      (Representation.character
        ((OddDOriginalLiteralMultiplicityR55.originalAction N rho (U p0) (theta p0)
          phi a hlabel hconj).comp B0.subtype)) ≠ 0} where
  toFun eta := ⟨VirtualFiberProduct.pullbackIrr
      (subgroupEquiv N B p0 phi hphi B0 himage) eta.val,
    (occurrence_pairing N rho U B theta j p0 phi hphi B0 himage
      a hlabel hconj hJbase eta.val).trans_ne eta.property⟩
  invFun eta := ⟨VirtualFiberProduct.pullbackIrr
      (subgroupEquiv N B p0 phi hphi B0 himage).symm eta.val, by
    have hp := occurrence_pairing N rho U B theta j p0 phi hphi B0 himage
      a hlabel hconj hJbase
      (VirtualFiberProduct.pullbackIrr (subgroupEquiv N B p0 phi hphi B0 himage).symm eta.val)
    have he : VirtualFiberProduct.pullbackIrr (subgroupEquiv N B p0 phi hphi B0 himage)
        (VirtualFiberProduct.pullbackIrr (subgroupEquiv N B p0 phi hphi B0 himage).symm
          eta.val) = eta.val := by
      apply Irr.ext
      intro b
      simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
    rw [he] at hp
    exact hp.symm.trans_ne eta.property⟩
  left_inv eta := by
    apply Subtype.ext
    apply Irr.ext
    intro b
    simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.apply_symm_apply]
  right_inv eta := by
    apply Subtype.ext
    apply Irr.ext
    intro b
    simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

/-- Coordinates of the actual enriched fibre, constructed through the
literal sigma fibre and the original rational subgroup. -/
def coordinates : {x : Index N rho U B theta j // x.1 = p0} ≃
    {eta : Irr B0 // characterInnerProduct (eta : B0 → ℂ)
      (Representation.character
        ((OddDOriginalLiteralMultiplicityR55.originalAction N rho (U p0) (theta p0)
          phi a hlabel hconj).comp B0.subtype)) ≠ 0} :=
  (fiberCoordinates N rho U B theta j p0).trans
    (occurringEquiv N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase)

theorem coordinates_apply (x : {x : Index N rho U B theta j // x.1 = p0}) (b : B0) :
    (coordinates N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase x).val b =
      (fiberCoordinates N rho U B theta j p0 x).val
        (subgroupEquiv N B p0 phi hphi B0 himage b) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

private theorem fiber_value (x : Index N rho U B theta j) (hp : x.1 = p0)
    (b : B x.1) (c : B p0) (hbc : (b : N) = (c : N)) :
    (fiberCoordinates N rho U B theta j p0 ⟨x,hp⟩).val c = x.2.val b := by
  rcases x with ⟨p, eta⟩
  dsimp only at hp
  cases hp
  have he : b = c := Subtype.ext hbc
  cases he
  rfl

variable [MulAction G Pair] [B0.Normal]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))
  (hfix : ∀ h : H, phi h • p0 = p0)

/-- The inverse-left transport law is forced by actual conjugation on
the SAME subgroup and the already constructed forward character action. -/
theorem coordinates_transport (h : H)
    (x : {x : Index N rho U B theta j // x.1 = p0}) (b : B0) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    (coordinates N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase
      ⟨phi h • x.val, by
        change phi h • x.val.1 = p0
        rw [x.property, hfix]⟩).val b =
    (coordinates N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase x).val
      ((MulAut.conjNormal h⁻¹) b) := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  rcases x with ⟨⟨p, eta⟩, hp⟩
  dsimp only at hp
  subst p
  let e := subgroupEquiv N B p0 phi hphi B0 himage
  let c : B p0 := e ((MulAut.conjNormal h⁻¹) b)
  have hc : (eB (phi h) p0 c : N) = (e b : N) := by
    apply Subtype.ext
    rw [hB]
    change phi h * ((c : N) : G) * (phi h)⁻¹ = ((e b : N) : G)
    have hcv := subgroupEquiv_val N B p0 phi hphi B0 himage
      ((MulAut.conjNormal h⁻¹) b)
    have hb := subgroupEquiv_val N B p0 phi hphi B0 himage b
    change ((c : N) : G) = phi (((MulAut.conjNormal h⁻¹) b) : H) at hcv
    change ((e b : N) : G) = phi (b : H) at hb
    rw [hcv, hb]
    change phi h * phi (h⁻¹ * (b : H) * (h⁻¹)⁻¹) * (phi h)⁻¹ = phi (b : H)
    simp only [map_mul, map_inv, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, inv_mul_cancel,
      mul_one, one_mul]
  calc
    _ = (fiberCoordinates N rho U B theta j p0
          ⟨phi h • (⟨p0,eta⟩ : Index N rho U B theta j), hfix h⟩).val (e b) :=
      coordinates_apply N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase _ b
    _ = (phi h • (⟨p0,eta⟩ : Index N rho U B theta j)).2.val (eB (phi h) p0 c) :=
      fiber_value N rho U B theta j p0 _ (hfix h) _ _ hc
    _ = eta.val c := OddDOriginalEnrichedActionR55.action_character
      N rho U B theta j eU eB hU hJ htheta hB (phi h) ⟨p0,eta⟩ c
    _ = _ := (coordinates_apply N rho U B theta j p0 phi hphi B0 himage
      a hlabel hconj hJbase ⟨⟨p0,eta⟩,rfl⟩ ((MulAut.conjNormal h⁻¹) b)).symm

end Feit.OddDOriginalRationalCoordinatesR55
