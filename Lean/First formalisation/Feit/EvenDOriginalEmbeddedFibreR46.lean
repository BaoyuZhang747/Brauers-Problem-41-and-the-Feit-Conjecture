import Feit.EvenDOriginalCommonFibreTransportR46

/-! Transport an actual branch fibre through its proved injective original
group embedding into the common ambient. Equality of the normal images is
the geometric group input; no fibre isomorphism or transported virtual
character is assumed. The larger full ambient causes no extra upper elements:
equality of quotient coordinates forces every upper point into the branch
image. This is used with the actual original automorphism embeddings. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalEmbeddedFibreR46
open VirtualDiagonalCentralizer VirtualFiberProduct

variable {A0 A : Type} [Group A0] [Group A]
  (N0 L0 : Subgroup A0) [N0.Normal] (N : Subgroup A) [N.Normal]
  (phi : A0 →* A) (hinj : Function.Injective phi) (hN : N0.map phi=N)

abbrev lower : Subgroup A := L0.map phi

def normalEquiv : N0 ≃* N :=
  (N0.equivMapOfInjective phi hinj).trans (MulEquiv.subgroupCongr hN)

@[simp] theorem normalEquiv_val (n : N0) :
    (normalEquiv N0 N phi hinj hN n : A)=phi n.val := rfl

def lowerNormalMap : N0.subgroupOf L0 →* N.subgroupOf (lower L0 phi) where
  toFun m := ⟨⟨phi m.val.val,Subgroup.mem_map.mpr ⟨m.val.val,m.val.property,rfl⟩⟩,by
    rw [← hN]
    exact Subgroup.mem_map.mpr ⟨m.val.val,m.property,rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one phi
  map_mul' m n := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul phi m.val.val n.val.val

include hinj in
theorem lowerNormalMap_bijective : Function.Bijective (lowerNormalMap N0 L0 N phi hN) := by
  constructor
  · intro m n h
    apply Subtype.ext
    apply Subtype.ext
    exact hinj (congrArg (fun z : N.subgroupOf (lower L0 phi) => z.val.val) h)
  · intro m
    obtain ⟨l,hl,heq⟩ := Subgroup.mem_map.mp m.val.property
    have hn : l ∈ N0 := by
      rw [← Subgroup.comap_map_eq_self_of_injective hinj N0]
      change phi l ∈ N0.map phi
      rw [hN,heq]
      exact m.property
    refine ⟨⟨⟨l,hl⟩,hn⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact heq

def lowerNormalEquiv : N0.subgroupOf L0 ≃* N.subgroupOf (lower L0 phi) :=
  MulEquiv.ofBijective (lowerNormalMap N0 L0 N phi hN)
    (lowerNormalMap_bijective N0 L0 N phi hinj hN)

@[simp] theorem lowerNormalEquiv_val (m : N0.subgroupOf L0) :
    (lowerNormalEquiv N0 L0 N phi hinj hN m).val.val=phi m.val.val := rfl

def fibreMap : VirtualDiagonalCentralizer.Ambient N0 L0 →*
    VirtualDiagonalCentralizer.Ambient N (lower L0 phi) where
  toFun x := ⟨(phi x.val.1,⟨phi x.val.2.val,
    Subgroup.mem_map.mpr ⟨x.val.2.val,x.val.2.property,rfl⟩⟩),by
    apply QuotientGroup.eq_iff_div_mem.mpr
    change phi x.val.1 / phi x.val.2.val ∈ N
    rw [← map_div,← hN]
    exact Subgroup.mem_map.mpr ⟨x.val.1/x.val.2.val,
      QuotientGroup.eq_iff_div_mem.mp x.property,rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_one phi
    · apply Subtype.ext
      exact map_one phi
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul phi x.val.1 y.val.1
    · apply Subtype.ext
      exact map_mul phi x.val.2.val y.val.2.val

include hinj in
theorem fibreMap_bijective : Function.Bijective (fibreMap N0 L0 N phi hN) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Prod.ext
    · exact hinj (congrArg (fun z : VirtualDiagonalCentralizer.Ambient N (lower L0 phi) => z.val.1) h)
    · apply Subtype.ext
      exact hinj (congrArg (fun z : VirtualDiagonalCentralizer.Ambient N (lower L0 phi) => z.val.2.val) h)
  · intro y
    obtain ⟨l,hl,heq⟩ := Subgroup.mem_map.mp y.val.2.property
    have hn : y.val.1/phi l ∈ N0.map phi := by
      rw [hN,heq]
      exact QuotientGroup.eq_iff_div_mem.mp y.property
    obtain ⟨n,hn,hnq⟩ := Subgroup.mem_map.mp hn
    let x : VirtualDiagonalCentralizer.Ambient N0 L0 := ⟨(n*l,⟨l,hl⟩),by
      change quotientProjection N0 (n*l)=quotientProjection N0 l
      rw [map_mul,show quotientProjection N0 n=1 from (QuotientGroup.eq_one_iff _).mpr hn,one_mul]⟩
    refine ⟨x,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change phi (n*l)=y.val.1
      rw [map_mul,hnq,div_mul_cancel]
    · apply Subtype.ext
      exact heq

def fibreEquiv : VirtualDiagonalCentralizer.Ambient N0 L0 ≃*
    VirtualDiagonalCentralizer.Ambient N (lower L0 phi) :=
  MulEquiv.ofBijective (fibreMap N0 L0 N phi hN)
    (fibreMap_bijective N0 L0 N phi hinj hN)

theorem normal_product (n : N0) (m : N0.subgroupOf L0) :
    fibreEquiv N0 L0 N phi hinj hN (normalProductInclusion N0 L0 (n,m))=
      normalProductInclusion N (lower L0 phi)
        (normalEquiv N0 N phi hinj hN n,lowerNormalEquiv N0 L0 N phi hinj hN m) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

variable [Finite A0] [Finite A]

/-- The SAME actual branch virtual character is transported to the full
ambient's fibre. Both prescribed normal characters and pairing are retained
through the explicitly constructed original normal isomorphisms. -/
theorem exists_embedded_virtual
    (chi : Irr N0) (theta : Irr (N0.subgroupOf L0))
    (v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N0 L0))
    (hvalues : ∀ z, VirtualCharacter.character v z ∈ theta.field)
    (hpair : characterInnerProduct
      (fun x : N0 × N0.subgroupOf L0 => VirtualCharacter.character v
        (normalProductInclusion N0 L0 x))
      (fun x => chi x.1 * star (theta x.2))=1) :
    ∃ w : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N (lower L0 phi)),
      (∀ z, VirtualCharacter.character w z ∈
        (pullbackIrr (lowerNormalEquiv N0 L0 N phi hinj hN).symm theta).field) ∧
      characterInnerProduct
        (fun x : N × N.subgroupOf (lower L0 phi) => VirtualCharacter.character w
          (normalProductInclusion N (lower L0 phi) x))
        (fun x => pullbackIrr (normalEquiv N0 N phi hinj hN).symm chi x.1 *
          star (pullbackIrr (lowerNormalEquiv N0 L0 N phi hinj hN).symm theta x.2))=1 := by
  let e := fibreEquiv N0 L0 N phi hinj hN
  let en := normalEquiv N0 N phi hinj hN
  let em := lowerNormalEquiv N0 L0 N phi hinj hN
  let w := pullbackVirtual e.symm v
  refine ⟨w,?_,?_⟩
  · intro z
    rw [VirtualCentralizer.pullbackIrr_field]
    change VirtualCharacter.character (pullbackVirtual e.symm v) z ∈ theta.field
    rw [pullbackVirtual_character]
    exact hvalues _
  · rw [← pairing_comp_equiv (en.prodCongr em)]
    have hv (x : N0 × N0.subgroupOf L0) :
        VirtualCharacter.character w
          (normalProductInclusion N (lower L0 phi) ((en.prodCongr em) x))=
        VirtualCharacter.character v (normalProductInclusion N0 L0 x) := by
      rw [pullbackVirtual_character]
      change VirtualCharacter.character v
        (e.symm (normalProductInclusion N (lower L0 phi) (en x.1,em x.2)))=_
      rw [← normal_product N0 L0 N phi hinj hN x.1 x.2]
      exact congrArg (VirtualCharacter.character v) (e.symm_apply_apply _)
    apply Eq.trans ?_ hpair
    congr 1
    · exact funext hv
    · funext x
      change pullbackIrr en.symm chi (en x.1) *
        star (pullbackIrr em.symm theta (em x.2))=chi x.1 * star (theta x.2)
      rw [pullbackIrr_apply,pullbackIrr_apply,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

end Feit.EvenDOriginalEmbeddedFibreR46
