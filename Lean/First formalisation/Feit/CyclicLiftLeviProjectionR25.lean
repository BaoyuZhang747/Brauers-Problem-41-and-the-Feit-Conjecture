import Feit.CyclicLiftInflatedSourceR14
import Feit.CyclicLiftRestrictionR15

/-! The actual Levi projection extends to the same cyclic carriers with n=1.
The generator and ambient quotient coordinate are preserved. No cyclic
projection, new extension, or quotient-character comparison is assumed. -/
noncomputable section
namespace Feit.CyclicLiftLeviProjectionR25
open CyclicAutomorphismAmbient (Ambient normal)
open CyclicLiftGeometryR14 (lower lift)
open CyclicLiftQuotientR14 (carrier generator lowerNormal eta)
open CyclicLiftSourceTransportR14 (lowerHom action)
open CyclicLiftInflatedSourceR14 (lowerAction lowerHom_conjugate)
open CyclicLiftRestrictionR15 (lowerEquiv)
open ParabolicLeviProjectionR13 (projection restrictMap)

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)

theorem quotient_generator (H : Subgroup S)
    (hH : H.map phi.toMonoidHom = H) :
    letI := lowerNormal phi H 1 hH (Subgroup.one_mem _)
    Subgroup.zpowers (QuotientGroup.mk' ((lower phi H).subgroupOf (carrier phi H 1))
      (generator phi H 1)) = ⊤ := by
  letI := lowerNormal phi H 1 hH (Subgroup.one_mem _)
  let e := eta phi H 1 hH (Subgroup.one_mem _) (orderOf phi) rfl
    (map_one phi) (by simpa only [one_pow] using H.one_mem)
  apply top_unique
  intro q _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    (CyclicAutomorphismAmbient.generator_spans phi (e q))
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨z, e.injective ?_⟩
  rw [map_zpow, CyclicLiftQuotientR14.eta_generator]
  exact hz

variable (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
  (hU : U.map phi.toMonoidHom = U)

local notation "HP" => carrier phi P 1
local notation "HL" => carrier phi L 1
local notation "NP" => Subgroup.subgroupOf (lower phi P) HP
local notation "NL" => Subgroup.subgroupOf (lower phi L) HL
local notation "pr" => projection P L U hLP hUP hdis hfactor

include hP in
theorem normalP : Subgroup.Normal NP := lowerNormal phi P 1 hP (Subgroup.one_mem _)
include hL in
theorem normalL : Subgroup.Normal NL := lowerNormal phi L 1 hL (Subgroup.one_mem _)

include hU in
theorem projection_action (p : P) :
    pr (lowerAction phi P 1 hP (Subgroup.one_mem _) p) =
      lowerAction phi L 1 hL (Subgroup.one_mem _) (pr p) := by
  let a := action phi (lift phi (1 : S))
  have hp : ∀ x ∈ P, a x ∈ P := fun x hx =>
    (lowerAction phi P 1 hP (Subgroup.one_mem _) ⟨x, hx⟩).property
  have hl : ∀ x ∈ L, a x ∈ L := fun x hx =>
    (lowerAction phi L 1 hL (Subgroup.one_mem _) ⟨x, hx⟩).property
  have hu : ∀ x ∈ U, a x ∈ U := by
    intro x hx
    change action phi (lift phi (1 : S)) x ∈ U
    rw [CyclicLiftSourceTransportR14.action_lift, map_one, one_mul]
    rw [← hU]
    exact ⟨x, hx, rfl⟩
  change pr (restrictMap a.toMonoidHom P P hp p) =
    restrictMap a.toMonoidHom L L hl (pr p)
  exact ParabolicLeviProjectionR13.projection_natural
    P L U hLP hUP hdis hfactor P L U hLP hUP hdis hfactor
    a.toMonoidHom hp hl hu p

def normalMap : NP →* HL :=
  (lowerHom phi L 1).comp ((pr).comp (lowerEquiv phi P 1).symm.toMonoidHom)

include hP hL hU in
theorem normalMap_conjugation :
    letI := normalP phi P hP
    (normalMap phi P L U hLP hUP hdis hfactor).comp
      (conjugationAction NP (generator phi P 1)).toMonoidHom =
      (MulAut.conj (generator phi L 1)).toMonoidHom.comp
        (normalMap phi P L U hLP hUP hdis hfactor) := by
  letI := normalP phi P hP
  apply MonoidHom.ext
  intro x
  obtain ⟨p, rfl⟩ := (lowerEquiv phi P 1).surjective x
  have hc : conjugationAction NP (generator phi P 1) (lowerEquiv phi P 1 p) =
      lowerEquiv phi P 1 (lowerAction phi P 1 hP (Subgroup.one_mem _) p) := by
    apply Subtype.ext
    change generator phi P 1 * lowerHom phi P 1 p * (generator phi P 1)⁻¹ = _
    exact lowerHom_conjugate phi P 1 hP (Subgroup.one_mem _) p
  change normalMap phi P L U hLP hUP hdis hfactor
      (conjugationAction NP (generator phi P 1) (lowerEquiv phi P 1 p)) = _
  rw [hc]
  change lowerHom phi L 1 (pr ((lowerEquiv phi P 1).symm
      (lowerEquiv phi P 1 (lowerAction phi P 1 hP (Subgroup.one_mem _) p)))) =
    generator phi L 1 * lowerHom phi L 1
      (pr ((lowerEquiv phi P 1).symm (lowerEquiv phi P 1 p))) * (generator phi L 1)⁻¹
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    projection_action phi P L U hLP hUP hdis hfactor hP hL hU]
  exact (lowerHom_conjugate phi L 1 hL (Subgroup.one_mem _) (pr p)).symm

theorem normalMap_power :
    letI := normalP phi P hP
    generator phi L 1 ^ orderOf (QuotientGroup.mk' NP (generator phi P 1)) =
      normalMap phi P L U hLP hUP hdis hfactor
        (CyclicQuotientActionExtension.powerElement NP (generator phi P 1)) := by
  letI := normalP phi P hP
  have ho : orderOf (QuotientGroup.mk' NP (generator phi P 1)) = orderOf phi :=
    CyclicLiftQuotientR14.generator_order phi P 1 hP (Subgroup.one_mem _)
      (orderOf phi) rfl (map_one phi) (by simpa only [one_pow] using P.one_mem)
  have hp (H : Subgroup S) : generator phi H 1 ^ orderOf phi = 1 := by
    apply Subtype.ext
    change lift phi (1 : S) ^ orderOf phi = 1
    rw [CyclicLiftGeometryR14.lift_power phi 1 (orderOf phi) rfl (map_one phi),
      one_pow, map_one]
  have he : CyclicQuotientActionExtension.powerElement NP (generator phi P 1) = 1 := by
    apply Subtype.ext
    change generator phi P 1 ^ orderOf (QuotientGroup.mk' NP (generator phi P 1)) = 1
    rw [ho, hp P]
  rw [ho, hp L, he, map_one]

def cyclicProjection : HP →* HL := by
  letI := normalP phi P hP
  exact CyclicQuotientActionExtension.extend NP (generator phi P 1)
    (normalMap phi P L U hLP hUP hdis hfactor) (generator phi L 1)
    (normalMap_conjugation phi P L U hLP hUP hdis hfactor hP hL hU)
    (quotient_generator phi P hP)
    (normalMap_power phi P L U hLP hUP hdis hfactor hP)

theorem projection_lowerHom (p : P) :
    cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
      (lowerHom phi P 1 p) = lowerHom phi L 1 (pr p) := by
  letI := normalP phi P hP
  have h := CyclicQuotientActionExtension.extend_subgroup NP (generator phi P 1)
    (normalMap phi P L U hLP hUP hdis hfactor) (generator phi L 1)
    (normalMap_conjugation phi P L U hLP hUP hdis hfactor hP hL hU)
    (quotient_generator phi P hP)
    (normalMap_power phi P L U hLP hUP hdis hfactor hP) (lowerEquiv phi P 1 p)
  change cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
    (lowerHom phi P 1 p) = lowerHom phi L 1
      (pr ((lowerEquiv phi P 1).symm (lowerEquiv phi P 1 p))) at h
  simpa only [MulEquiv.symm_apply_apply] using h

theorem projection_generator :
    cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
      (generator phi P 1) = generator phi L 1 := by
  letI := normalP phi P hP
  exact CyclicQuotientActionExtension.extend_generator _ _ _ _ _ _ _

include hLP in
theorem carrier_le : HL ≤ HP :=
  sup_le_sup (Subgroup.map_mono hLP) le_rfl

def inclusion : HL →* HP := Subgroup.inclusion (carrier_le phi P L hLP)

theorem projection_inclusion (x : HL) :
    cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
      (inclusion phi P L hLP x) = x := by
  letI := normalL phi L hL
  have he : (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU).comp
      (inclusion phi P L hLP) = MonoidHom.id HL := by
    apply CyclicQuotientActionExtension.hom_ext NL (generator phi L 1)
      (quotient_generator phi L hL)
    · apply MonoidHom.ext
      intro y
      obtain ⟨l, rfl⟩ := (lowerEquiv phi L 1).surjective y
      change cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
        (lowerHom phi P 1 (Subgroup.inclusion hLP l)) = lowerHom phi L 1 l
      rw [projection_lowerHom, ParabolicLeviProjectionR13.projection_levi]
    · exact projection_generator phi P L U hLP hUP hdis hfactor hP hL hU
  exact DFunLike.congr_fun he x

theorem projection_surjective :
    Function.Surjective (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) :=
  fun x => ⟨inclusion phi P L hLP x,
    projection_inclusion phi P L U hLP hUP hdis hfactor hP hL hU x⟩

theorem projection_ambient_quotient (x : HP) :
    QuotientGroup.mk' (normal phi)
      ((cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU x : HL) : Ambient phi) =
      QuotientGroup.mk' (normal phi) (x : Ambient phi) := by
  letI := normalP phi P hP
  let qL := (QuotientGroup.mk' (normal phi)).comp (carrier phi L 1).subtype
  let qP := (QuotientGroup.mk' (normal phi)).comp (carrier phi P 1).subtype
  have he : qL.comp (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU) = qP := by
    apply CyclicQuotientActionExtension.hom_ext NP (generator phi P 1)
      (quotient_generator phi P hP)
    · apply MonoidHom.ext
      intro y
      obtain ⟨p, rfl⟩ := (lowerEquiv phi P 1).surjective y
      change qL (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
        (lowerHom phi P 1 p)) = qP (lowerHom phi P 1 p)
      rw [projection_lowerHom]
      have hl : qL (lowerHom phi L 1 (pr p)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (SemidirectProduct.rightHom_inl _)
      have hp : qP (lowerHom phi P 1 p) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (SemidirectProduct.rightHom_inl _)
      exact hl.trans hp.symm
    · change qL (cyclicProjection phi P L U hLP hUP hdis hfactor hP hL hU
        (generator phi P 1)) = qP (generator phi P 1)
      rw [projection_generator]
      rfl
  exact DFunLike.congr_fun he x

end Feit.CyclicLiftLeviProjectionR25
