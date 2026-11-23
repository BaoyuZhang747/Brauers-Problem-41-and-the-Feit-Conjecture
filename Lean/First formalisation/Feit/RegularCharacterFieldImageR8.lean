import Feit.RegularExtensionCharacterStabilizersR8
import Feit.CyclicImageStepR8
import Feit.TwoStepBinaryNormalFormR8

/-! The smaller field image belongs to the actual character intersection
inside a genuine regular extension. The mixed lift and its full power defect
are retained. This auxiliary is later applied to the original source groups. -/
noncomputable section
namespace Feit.RegularCharacterFieldImageR8
variable {E Q : Type*} [Group E] [CommGroup Q] [Finite Q]
  (N : Type) [Group N] (act : E→*MulAut N) (chi : Irr N)
  (L : Subgroup E) (a t : E) (pi : E→*Q)

def group0 : Subgroup E := L⊔Subgroup.closure ({a,t}:Set E)
def B : Subgroup E := (SelectorStabilizerGeometryR2.automorphisms chi).comap act⊓group0 L a t
def B1 : Subgroup E := (SelectorStabilizerGeometryR2.automorphisms chi).comap act⊓(L⊔Subgroup.zpowers t)
def fieldImage : Subgroup Q := (B N act chi L a t).map pi

theorem group0_eq : group0 L a t=L⊔Subgroup.zpowers t⊔Subgroup.zpowers a := by
  rw [group0,show ({a,t}:Set E)={a}∪{t} by ext x;simp [or_comm],
    Subgroup.closure_union,←Subgroup.zpowers_eq_closure,←Subgroup.zpowers_eq_closure]
  ac_rfl

variable (hL : L≤pi.ker) (htpi : pi t=1)

include hL htpi in
theorem group0_image : (group0 L a t).map pi=Subgroup.zpowers (pi a) := by
  rw [group0_eq,Subgroup.map_sup,Subgroup.map_sup,
    (Subgroup.map_eq_bot_iff _).mpr hL,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
    htpi,Subgroup.zpowers_one_eq_bot,bot_sup_eq,bot_sup_eq]

include hL htpi in
theorem image_le : fieldImage N act chi L a t pi≤Subgroup.zpowers (pi a) := by
  rw [←group0_image L a t pi hL htpi]
  exact Subgroup.map_mono inf_le_right

include hL htpi in
theorem image_data : Nat.card (fieldImage N act chi L a t pi)∣orderOf (pi a) ∧
    0<orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi) ∧
    (orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi))*Nat.card (fieldImage N act chi L a t pi)=orderOf (pi a) ∧
    fieldImage N act chi L a t pi=Subgroup.zpowers ((pi a)^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi))) ∧
    orderOf ((pi a)^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi)))=Nat.card (fieldImage N act chi L a t pi) :=
  CyclicImageStepR8.subgroup_data (pi a) _ (image_le N act chi L a t pi hL htpi)

variable (hker : group0 L a t⊓pi.ker=L⊔Subgroup.zpowers t)

include hker in
theorem restricted_kernel : (pi.comp (B N act chi L a t).subtype).ker=
    (B1 N act chi L t).subgroupOf (B N act chi L a t) := by
  ext x
  change pi x.val=1 ↔ (x.val∈(SelectorStabilizerGeometryR2.automorphisms chi).comap act ∧ x.val∈L⊔Subgroup.zpowers t)
  constructor
  · intro hx
    exact ⟨x.property.1,hker.le ⟨x.property.2,hx⟩⟩
  · intro hx
    exact (hker.ge hx.2).2

include hL htpi hker in
theorem mixed_generator
    (ht : t∈Subgroup.normalizer (L:Set E)) (hsq : t^2∈L) :
    ∃x : B N act chi L a t,∃l∈L,∃e : ℕ,e≤1 ∧
      x.val=l*t^e*a^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi)) ∧
      pi x.val=(pi a)^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi)) ∧
      Subgroup.zpowers (pi x.val)=fieldImage N act chi L a t pi ∧
      orderOf (pi x.val)=Nat.card (fieldImage N act chi L a t pi) ∧
      x.val^(Nat.card (fieldImage N act chi L a t pi))∈B1 N act chi L t := by
  obtain ⟨_,_,_,hgen,ho⟩ := image_data N act chi L a t pi hL htpi
  have hmem : (pi a)^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi))∈fieldImage N act chi L a t pi := by
    exact (congrArg (fun J : Subgroup Q =>
      (pi a)^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi))∈J) hgen).mpr (Subgroup.mem_zpowers _)
  obtain ⟨x,hx,hxpi⟩ := hmem
  have haU : a∈group0 L a t := Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have hdiff : x*(a^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi)))⁻¹∈L⊔Subgroup.zpowers t := by
    apply hker.le
    refine ⟨(group0 L a t).mul_mem hx.2 ((group0 L a t).inv_mem ((group0 L a t).pow_mem haU _)),?_⟩
    change pi (x*(a^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi)))⁻¹)=1
    rw [map_mul,map_inv,map_pow,hxpi,mul_inv_cancel]
  obtain ⟨l,hl,e,he,heq0⟩ := TwoStepBinaryNormalFormR8.middle_expression L t ht hsq _ hdiff
  have heq := mul_inv_eq_iff_eq_mul.mp heq0
  refine ⟨⟨x,hx⟩,l,hl,e,he,heq,hxpi,?_,?_,?_⟩
  · rw [hxpi]
    exact hgen.symm
  · rw [hxpi]
    exact ho
  · have hxpow := (B N act chi L a t).pow_mem hx (Nat.card (fieldImage N act chi L a t pi))
    refine ⟨hxpow.1,hker.le ⟨hxpow.2,?_⟩⟩
    change pi (x^Nat.card (fieldImage N act chi L a t pi))=1
    have hh := pow_orderOf_eq_one ((pi a)^(orderOf (pi a)/Nat.card (fieldImage N act chi L a t pi)))
    rw [ho] at hh
    simpa only [map_pow,hxpi] using hh

include hL htpi hker in
theorem trivial_image (hr : Nat.card (fieldImage N act chi L a t pi)=1) :
    B N act chi L a t=B1 N act chi L t := by
  have hgen := (image_data N act chi L a t pi hL htpi).2.2.2.1
  have hbot : fieldImage N act chi L a t pi=⊥ := by
    simpa only [hr,Nat.div_one,pow_orderOf_eq_one,Subgroup.zpowers_one_eq_bot] using hgen
  ext x
  constructor
  · intro hx
    have hm : pi x∈fieldImage N act chi L a t pi := ⟨x,hx,rfl⟩
    have hz : pi x=1 := by simpa only [hbot,Subgroup.mem_bot] using hm
    exact ⟨hx.1,hker.le ⟨hx.2,hz⟩⟩
  · intro hx
    exact ⟨hx.1,(hker.ge hx.2).1⟩

end Feit.RegularCharacterFieldImageR8
