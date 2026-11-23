import Feit.FinitePairedCharacterIntersectionR7
import Feit.CyclicImageStepR8
import Feit.TwoStepBinaryNormalFormR8

/-! The actual character intersection supplies the smaller field-image
order and the required mixed generator. Its graph factor and power defect
remain literal. This is an automorphism-image result; the regular extension
and the beta-stabilizer identification are separate joins. -/
noncomputable section
set_option quotPrecheck false
namespace Feit.FinitePairedCharacterGeneratorR8
open EmbeddedAutomorphismPairsR7 FinitePairedWordGroupsR7
open FinitePairedCharacterIntersectionR7
variable {G Q : Type*} {H : Type} [Group G] [Group H] [CommGroup Q] [Finite Q]
  (j : H→*G) (chi : Irr H) (M : Subgroup G) (a t : pairs j) (v w : H)
  (pi : MulAut H→*Q) (hinner : ∀u : H,pi (MulAut.conj u)=1)
  (hpiT : pi (finiteAction j t)=1)

local notation "BB" => B j chi M a t v w
local notation "KK" => B00 j M t w
local notation "UU" => B0 j M a t v w
local notation "EE" => (B j chi M a t v w).map pi
local notation "phi" => pi (finiteAction j a)

include hinner hpiT in
theorem image_le : EE≤Subgroup.zpowers phi := by
  rw [←field_image j pi hinner M a t v w hpiT]
  exact Subgroup.map_mono inf_le_right

include hinner hpiT in
theorem image_data : Nat.card EE∣orderOf phi ∧ 0<orderOf phi/Nat.card EE ∧
    (orderOf phi/Nat.card EE)*Nat.card EE=orderOf phi ∧
    EE=Subgroup.zpowers (phi^(orderOf phi/Nat.card EE)) ∧
    orderOf (phi^(orderOf phi/Nat.card EE))=Nat.card EE :=
  CyclicImageStepR8.subgroup_data phi EE (image_le j chi M a t v w pi hinner hpiT)

include hinner hpiT in
theorem exists_mixed_generator
    (ht : MulAut.conj w*finiteAction j t∈Subgroup.normalizer ((inner j M):Set _))
    (hsq : (MulAut.conj w*finiteAction j t)^2∈inner j M)
    (ha : MulAut.conj v*finiteAction j a∈Subgroup.normalizer (KK:Set _))
    (hker : UU⊓pi.ker=KK) :
    ∃x : BB, ∃m∈inner j M, ∃e : ℕ,e≤1 ∧
      x.val=m*(MulAut.conj w*finiteAction j t)^e*
        (MulAut.conj v*finiteAction j a)^(orderOf phi/Nat.card EE) ∧
      pi x.val=phi^(orderOf phi/Nat.card EE) ∧
      Subgroup.zpowers (pi x.val)=EE ∧
      orderOf (pi x.val)=Nat.card EE ∧
      x.val^(Nat.card EE)∈B1 j chi M t w := by
  obtain ⟨hdiv,hpos,hmul,hgen,ho⟩ := image_data j chi M a t v w pi hinner hpiT
  have hmem : phi^(orderOf phi/Nat.card EE)∈EE := by
    exact (congrArg (fun K : Subgroup Q => phi^(orderOf phi/Nat.card EE)∈K) hgen).mpr
      (Subgroup.mem_zpowers (phi^(orderOf phi/Nat.card EE)))
  obtain ⟨x,hx,hxpi⟩ := hmem
  have hpiA : pi (MulAut.conj v*finiteAction j a)=phi := by
    rw [map_mul,hinner,one_mul]
  let u := MulAut.conj v*finiteAction j a
  let d := orderOf phi/Nat.card EE
  have hu : u∈UU := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hxU : x*(u^d)⁻¹∈UU := (B0 j M a t v w).mul_mem hx.2
    ((B0 j M a t v w).inv_mem ((B0 j M a t v w).pow_mem hu d))
  have hz0 : pi (x*(u^d)⁻¹)=1 := by
    rw [map_mul,map_inv,map_pow,hpiA,hxpi,mul_inv_cancel]
  have hxK : x*(u^d)⁻¹∈KK := by rw [←hker]; exact ⟨hxU,hz0⟩
  obtain ⟨m,hm,e,he,heq0⟩ := TwoStepBinaryNormalFormR8.middle_expression
    (inner j M) (MulAut.conj w*finiteAction j t) ht hsq _ hxK
  have heq : x=m*(MulAut.conj w*finiteAction j t)^e*u^d :=
    mul_inv_eq_iff_eq_mul.mp heq0
  refine ⟨⟨x,hx⟩,m,hm,e,he,heq,hxpi,?_,?_,?_⟩
  · rw [hxpi]
    exact hgen.symm
  · rw [hxpi]
    exact ho
  · have hxpow : x^(Nat.card EE)∈BB := (B j chi M a t v w).pow_mem hx _
    have hz : pi (x^(Nat.card EE))=1 := by
      have hh := pow_orderOf_eq_one (phi^(orderOf phi/Nat.card EE))
      rw [ho] at hh
      simpa only [map_pow,hxpi] using hh
    have hk : x^(Nat.card EE)∈KK := by
      rw [←hker]
      exact ⟨hxpow.2,hz⟩
    exact ⟨hxpow.1,hk⟩

include hinner hpiT in
theorem trivial_image (hker : UU⊓pi.ker=KK) (hr : Nat.card EE=1) :
    BB=B1 j chi M t w := by
  have hg := (image_data j chi M a t v w pi hinner hpiT).2.2.2.1
  have hbot : EE=⊥ := by
    simpa only [hr,Nat.div_one,pow_orderOf_eq_one,Subgroup.zpowers_one_eq_bot] using hg
  ext x
  constructor
  · intro hx
    have hm : pi x∈EE := ⟨x,hx,rfl⟩
    have hz : pi x=1 := by simpa only [hbot,Subgroup.mem_bot] using hm
    refine ⟨hx.1,?_⟩
    rw [←hker]
    exact ⟨hx.2,hz⟩
  · intro hx
    exact ⟨hx.1,(show KK≤UU from le_sup_left) hx.2⟩

end Feit.FinitePairedCharacterGeneratorR8
