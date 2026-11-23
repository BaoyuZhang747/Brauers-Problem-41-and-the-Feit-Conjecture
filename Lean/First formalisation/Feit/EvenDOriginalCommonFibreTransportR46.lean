import Feit.EvenDOriginalFibreRestrictionR43
import Feit.VirtualCentralizerTheorem

/-! The original constructed subgroup, after conjugation to the same Levi,
is the whole lower preimage in the full pair stabilizer. This uses precisely
its containment of the original normal intersection and its quotient image.
The full lower stabilizer need not split. The resulting fibre isomorphism
transports the actual virtual character, its field and coefficient one while
retaining the same upper normal element and lower normal element.

The original conjugation/embedding and equality of the selected Levi series
are separate application obligations. No independently matched pair replaces
the virtual character needed for the manuscript's final 3 minus 2 argument. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonFibreTransportR46
open VirtualDiagonalCentralizer EvenDTrialityCommonFibreR43 VirtualFiberProduct

variable {A : Type} [Group A] (N H L : Subgroup A) [N.Normal]
  (Actor : Subgroup (A ⧸ N))
  (hLH : L ≤ H) (hnormal : N ⊓ H ≤ L)
  (himage : L.map (quotientProjection N)=Actor)

include hLH hnormal himage in
/-- The source's contains-M and onto-A_i statements imply exact equality
with H_i; no equality of constructed groups is assumed. -/
theorem original_lower_preimage :
    L=H ⊓ Actor.comap (quotientProjection N) := by
  apply le_antisymm
  · intro x hx
    refine ⟨hLH hx,?_⟩
    change quotientProjection N x ∈ Actor
    rw [← himage]
    exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
  · intro x hx
    have hq : quotientProjection N x ∈ L.map (quotientProjection N) := by
      rw [himage]
      exact hx.2
    obtain ⟨l,hl,heq⟩ := Subgroup.mem_map.mp hq
    have hn : x*l⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change quotientProjection N (x*l⁻¹)=1
      rw [map_mul,map_inv,heq,mul_inv_cancel]
    have hh : x*l⁻¹ ∈ H := H.mul_mem hx.1 (H.inv_mem (hLH hl))
    have hprod := L.mul_mem (hnormal ⟨hn,hh⟩) hl
    simpa only [inv_mul_cancel_right] using hprod

/-- Both lower normal groups are the original intersection M, in subtype
coordinates. This equivalence retains the ambient group element literally. -/
def normalEquiv : N.subgroupOf L ≃* N.subgroupOf H where
  toFun m := ⟨⟨m.val.val,hLH m.val.property⟩,m.property⟩
  invFun m := ⟨⟨m.val.val,hnormal ⟨m.property,m.val.property⟩⟩,m.property⟩
  left_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' m n := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The actual branch fibre is the actual preimage in the single full fibre.
The full H is arbitrary and is not replaced by M semidirect A. -/
def fibreEquiv : VirtualDiagonalCentralizer.Ambient N L ≃*
    preimageActor N H Actor where
  toFun x := ⟨⟨(x.val.1,⟨x.val.2.val,hLH x.val.2.property⟩),x.property⟩,by
    change quotientProjection N x.val.1 ∈ Actor
    have hx : quotientProjection N x.val.1=quotientProjection N x.val.2.val := x.property
    rw [hx,← himage]
    exact Subgroup.mem_map.mpr ⟨x.val.2.val,x.val.2.property,rfl⟩⟩
  invFun x := ⟨(x.val.val.1,⟨x.val.val.2.val,by
      rw [original_lower_preimage N H L Actor hLH hnormal himage]
      refine ⟨x.val.val.2.property,?_⟩
      change quotientProjection N x.val.val.2.val ∈ Actor
      have hx : quotientProjection N x.val.val.1=quotientProjection N x.val.val.2.val := x.val.property
      rw [← hx]
      exact x.property⟩),x.val.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

variable [Finite A]

/-- The two actual normal coordinates are unchanged in the common fibre. -/
theorem normal_product (n : N) (m : N.subgroupOf L) :
    fibreEquiv N H L Actor hLH hnormal himage
      (normalProductInclusion N L (n,m))=
    intoSubgroup N H (preimageActor N H Actor) (normal_le_preimageActor N H Actor)
      (n,normalEquiv N H L hLH hnormal m) := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

include himage in
/-- Transport the constructed branch virtual character to D_i. Its same
normal coefficient and value field are proved after the literal inclusion;
this is the input required by the already checked common-fibre induction. -/
theorem exists_original_preimage_virtual
    (chi : Irr N) (theta : Irr (N.subgroupOf L))
    (v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L))
    (hvalues : ∀ z, VirtualCharacter.character v z ∈ theta.field)
    (hpair : characterInnerProduct
      (fun x : N × N.subgroupOf L => VirtualCharacter.character v
        (normalProductInclusion N L x))
      (fun x => chi x.1 * star (theta x.2))=1) :
    ∃ w : VirtualCharacter (preimageActor N H Actor),
      (∀ z, VirtualCharacter.character w z ∈
        (pullbackIrr (normalEquiv N H L hLH hnormal).symm theta).field) ∧
      characterInnerProduct
        (fun x : N × N.subgroupOf H => VirtualCharacter.character w
          (intoSubgroup N H (preimageActor N H Actor)
            (normal_le_preimageActor N H Actor) x))
        (fun x => chi x.1 * star
          (pullbackIrr (normalEquiv N H L hLH hnormal).symm theta x.2))=1 := by
  let e := fibreEquiv N H L Actor hLH hnormal himage
  let me := normalEquiv N H L hLH hnormal
  let w := pullbackVirtual e.symm v
  refine ⟨w,?_,?_⟩
  · intro z
    rw [VirtualCentralizer.pullbackIrr_field]
    change VirtualCharacter.character (pullbackVirtual e.symm v) z ∈ theta.field
    rw [pullbackVirtual_character]
    exact hvalues _
  · rw [← pairing_comp_equiv ((MulEquiv.refl N).prodCongr me)]
    have hv (x : N × N.subgroupOf L) :
        VirtualCharacter.character w
          (intoSubgroup N H (preimageActor N H Actor)
            (normal_le_preimageActor N H Actor)
            (((MulEquiv.refl N).prodCongr me) x))=
          VirtualCharacter.character v (normalProductInclusion N L x) := by
      rw [pullbackVirtual_character]
      change VirtualCharacter.character v
        (e.symm (intoSubgroup N H (preimageActor N H Actor)
          (normal_le_preimageActor N H Actor) (x.1,me x.2)))=_
      rw [← normal_product N H L Actor hLH hnormal himage x.1 x.2]
      exact congrArg (VirtualCharacter.character v) (e.symm_apply_apply _)
    apply Eq.trans ?_ hpair
    congr 1
    · exact funext hv
    · funext x
      change chi x.1 * star (pullbackIrr me.symm theta (me x.2)) =
        chi x.1 * star (theta x.2)
      rw [pullbackIrr_apply, MulEquiv.symm_apply_apply]

end Feit.EvenDOriginalCommonFibreTransportR46
