import Feit.PerfectCentralExtension
import Feit.PerfectCommutators

/-!
# The actual chief section inside a replacement group

The groups below are literal intersections and derived subgroups in the
given ambient group. The replacement product geometry implies the quotient
identification; perfectness and centerlessness are properties of the given
chief quotient, not assumed properties of its central extension.
-/

noncomputable section
namespace Feit.ReplacementChiefGeometry
open scoped commutatorElement

variable {A : Type*} [Group A] (V Z L : Subgroup A)
  [V.Normal] [Z.Normal] [L.Normal]

abbrev K1 : Subgroup A := L ⊓ V
abbrev C : Subgroup A := V ⊓ Z

omit [V.Normal] [Z.Normal] [L.Normal] in
theorem C_le_K1 (hZL : Z ≤ L) : C V Z ≤ K1 V L :=
  fun _ h => ⟨hZL h.2, h.1⟩

def quotientMap : K1 V L →* L ⧸ Z.subgroupOf L :=
  (QuotientGroup.mk' (Z.subgroupOf L)).comp (Subgroup.inclusion inf_le_left)

omit [V.Normal] [L.Normal] in
theorem quotientMap_surjective (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤) :
    Function.Surjective (quotientMap V Z L) := by
  intro q
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf L) q
  have hl : (l : A) ∈ V ⊔ Z := hcover.symm ▸ Subgroup.mem_top _
  obtain ⟨v, hv, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp hl
  have hvL : v ∈ L := by
    have hv' : v = (l : A) * z⁻¹ := (eq_mul_inv_iff_mul_eq).mpr he
    rw [hv']
    exact L.mul_mem l.property (L.inv_mem (hZL hz))
  refine ⟨⟨v, hvL, hv⟩, ?_⟩
  have heL : (⟨v, hvL⟩ : L) * ⟨z, hZL hz⟩ = l := Subtype.ext he
  have hzq : QuotientGroup.mk' (Z.subgroupOf L) (⟨z, hZL hz⟩ : L) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hz
  change QuotientGroup.mk' (Z.subgroupOf L) (⟨v, hvL⟩ : L) = _
  rw [← heL, map_mul, hzq, mul_one]

omit [V.Normal] [L.Normal] in
theorem quotientMap_kernel : (quotientMap V Z L).ker = (C V Z).subgroupOf (K1 V L) := by
  ext k
  constructor
  · intro h
    exact ⟨k.property.2, (QuotientGroup.eq_one_iff (N := Z.subgroupOf L)
      (Subgroup.inclusion (show K1 V L ≤ L from inf_le_left) k)).mp h⟩
  · intro h
    exact (QuotientGroup.eq_one_iff (N := Z.subgroupOf L)
      (Subgroup.inclusion (show K1 V L ≤ L from inf_le_left) k)).mpr h.2

def quotientEquiv (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤) :
    (K1 V L) ⧸ (C V Z).subgroupOf (K1 V L) ≃* L ⧸ Z.subgroupOf L :=
  (QuotientGroup.quotientMulEquivOfEq (quotientMap_kernel V Z L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotientMap V Z L)
      (quotientMap_surjective V Z L hZL hcover))

omit [V.Normal] [Z.Normal] [L.Normal] in
theorem central_kernel (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A)) :
    (C V Z).subgroupOf (K1 V L) ≤ Subgroup.center (K1 V L) := by
  intro c hc
  apply Subgroup.mem_center_iff.mpr
  intro k
  apply Subtype.ext
  exact hcentral hc k k.property.2

theorem center_eq_kernel (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    Subgroup.center (K1 V L) = (C V Z).subgroupOf (K1 V L) := by
  apply le_antisymm
  · intro k hk
    have hq : quotientMap V Z L k ∈ Subgroup.center (L ⧸ Z.subgroupOf L) := by
      apply Subgroup.mem_center_iff.mpr
      intro q
      obtain ⟨x, rfl⟩ := quotientMap_surjective V Z L hZL hcover q
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hk x]
    rw [← quotientMap_kernel]
    change quotientMap V Z L k = 1
    exact Subgroup.mem_bot.mp (hcenter ▸ hq)
  · exact central_kernel V Z L hcentral

theorem commutator_Z_le : ⁅K1 V L, Z⁆ ≤ C V Z :=
  le_inf ((Subgroup.commutator_le_left _ _).trans inf_le_right)
    (Subgroup.commutator_le_right _ _)

theorem quotient_perfect (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    Group.IsPerfect ((K1 V L) ⧸ (C V Z).subgroupOf (K1 V L)) :=
  Group.IsPerfect.ofSurjective (f := (quotientEquiv V Z L hZL hcover).symm.toMonoidHom)
    (quotientEquiv V Z L hZL hcover).symm.surjective

/-- The derived subgroup, embedded in the original replacement group. -/
def derived : Subgroup A := (commutator (K1 V L)).map (K1 V L).subtype

omit [V.Normal] [L.Normal] in
theorem derived_eq : derived V L = ⁅K1 V L, K1 V L⁆ := Subgroup.map_subtype_commutator _

instance derived_normal : (derived V L).Normal := by
  rw [derived_eq]
  infer_instance

theorem derived_le : derived V L ≤ K1 V L := by
  rw [derived_eq]
  exact Subgroup.commutator_le_left _ _

theorem derived_perfect (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)] : Group.IsPerfect (derived V L) := by
  let := quotient_perfect V Z L hZL hcover
  let := commutator_isPerfect_of_central_perfect_quotient
    ((C V Z).subgroupOf (K1 V L)) (central_kernel V Z L hcentral)
  exact Group.IsPerfect.map (K1 V L).subtype

theorem factor (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    ∀ k : K1 V L, ∃ n : derived V L, ∃ c : C V Z, (k : A) = n * c := by
  let := quotient_perfect V Z L hZL hcover
  intro k
  obtain ⟨n, hn, c, hc, he⟩ :=
    exists_commutator_mul_of_perfect_quotient ((C V Z).subgroupOf (K1 V L)) k
  exact ⟨⟨n, ⟨n, hn, rfl⟩⟩, ⟨c, hc⟩, (congrArg Subtype.val he).symm⟩

theorem derived_sup_C (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)] : derived V L ⊔ C V Z = K1 V L := by
  apply le_antisymm (sup_le (derived_le V L) (C_le_K1 V Z L hZL))
  intro k hk
  obtain ⟨n, c, he⟩ := factor V Z L hZL hcover ⟨k, hk⟩
  rw [show k = (n : A) * c from he]
  exact (derived V L ⊔ C V Z).mul_mem
    ((show derived V L ≤ derived V L ⊔ C V Z from le_sup_left) n.property)
    ((show C V Z ≤ derived V L ⊔ C V Z from le_sup_right) c.property)

def derivedQuotientMap : derived V L →* L ⧸ Z.subgroupOf L :=
  (quotientMap V Z L).comp (Subgroup.inclusion (derived_le V L))

theorem derivedQuotientMap_surjective (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    Function.Surjective (derivedQuotientMap V Z L) := by
  intro q
  obtain ⟨k, rfl⟩ := quotientMap_surjective V Z L hZL hcover q
  obtain ⟨n, c, he⟩ := factor V Z L hZL hcover k
  refine ⟨n, ?_⟩
  have heK : k = Subgroup.inclusion (derived_le V L) n *
      Subgroup.inclusion (C_le_K1 V Z L hZL) c := Subtype.ext he
  have hc : quotientMap V Z L (Subgroup.inclusion (C_le_K1 V Z L hZL) c) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact c.property.2
  change quotientMap V Z L (Subgroup.inclusion (derived_le V L) n) = _
  rw [heK, map_mul, hc, mul_one]

theorem derivedQuotientMap_kernel :
    (derivedQuotientMap V Z L).ker = (C V Z).subgroupOf (derived V L) := by
  ext n
  constructor
  · intro h
    exact ⟨(derived_le V L n.property).2,
      (QuotientGroup.eq_one_iff (N := Z.subgroupOf L)
        (Subgroup.inclusion ((derived_le V L).trans inf_le_left) n)).mp h⟩
  · intro h
    exact (QuotientGroup.eq_one_iff (N := Z.subgroupOf L)
      (Subgroup.inclusion ((derived_le V L).trans inf_le_left) n)).mpr h.2

theorem derived_center_eq (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    Subgroup.center (derived V L) = (C V Z).subgroupOf (derived V L) := by
  apply le_antisymm
  · intro n hn
    have hq : derivedQuotientMap V Z L n ∈ Subgroup.center (L ⧸ Z.subgroupOf L) := by
      apply Subgroup.mem_center_iff.mpr
      intro q
      obtain ⟨x, rfl⟩ := derivedQuotientMap_surjective V Z L hZL hcover q
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hn x]
    rw [← derivedQuotientMap_kernel]
    change derivedQuotientMap V Z L n = 1
    exact Subgroup.mem_bot.mp (hcenter ▸ hq)
  · intro c hc
    apply Subgroup.mem_center_iff.mpr
    intro n
    apply Subtype.ext
    exact hcentral hc n (derived_le V L n.property).2

theorem derived_center_map (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    (Subgroup.center (derived V L)).map (derived V L).subtype = derived V L ⊓ C V Z := by
  rw [derived_center_eq V Z L hZL hcover hcentral hcenter,
    Subgroup.subgroupOf_map_subtype, inf_comm]

def derivedQuotientCenterEquiv (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    (derived V L) ⧸ Subgroup.center (derived V L) ≃* L ⧸ Z.subgroupOf L :=
  (QuotientGroup.quotientMulEquivOfEq
    ((derived_center_eq V Z L hZL hcover hcentral hcenter).trans
      (derivedQuotientMap_kernel V Z L).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (derivedQuotientMap V Z L)
      (derivedQuotientMap_surjective V Z L hZL hcover))

theorem derived_commutes_Z (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
    (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
    [Group.IsPerfect (L ⧸ Z.subgroupOf L)] : ⁅derived V L, Z⁆ = ⊥ := by
  let := derived_perfect V Z L hZL hcover hcentral
  apply commutator_eq_bot_of_perfect_of_le_centralizer
  have hcomm : ⁅derived V L, Z⁆ ≤ C V Z :=
    (Subgroup.commutator_mono (derived_le V L) le_rfl).trans (commutator_Z_le V Z L)
  exact hcomm.trans (hcentral.trans (Subgroup.centralizer_le
    ((derived_le V L).trans inf_le_right)))

end Feit.ReplacementChiefGeometry
