import Feit.CentralCharacter
import Feit.FixedCoverCarrierLineR36
import Feit.E6CyclicSubgroupR38
import Feit.FaithfulCyclicCharacterExtensionR12

/-! Original EF6 cubic-central product line. The same prescribed cyclic
generator and the actual central character produce beta on Z times L.
The sign-only fixed-cover result is not used: the cubic line is retained
and its field is absorbed by 3 dividing the actual cyclic order.
The original geometric separation L intersect Z = 1 is still internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulCentralProductLineR54

/-- Construct the actual proper abelian lower base and its same central
scalar. No lower line or value-field outcome is supplied. -/
theorem exists_original_line
    {N : Type*} [Group N] [Finite N] [IsCyclic (Subgroup.center N)]
    (rho : OrdinaryIrreducibleCharacter N)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hnoncomm : ¬ IsMulCommutative N)
    (a0 : N) (l : ℕ) (hl : 0 < l) (ha0 : orderOf a0 = l)
    (h3l : 3 ∣ l) (hd : Disjoint (Subgroup.center N) (Subgroup.zpowers a0)) :
    let M := Subgroup.center N ⊔ Subgroup.zpowers a0
    M < ⊤ ∧ ∃ beta : M →* ℂˣ,
      (∀ z : Subgroup.center N, beta (Subgroup.inclusion le_sup_left z) = rho.centralCharacter z) ∧
      beta ⟨a0,Subgroup.mem_sup_right (Subgroup.mem_zpowers a0)⟩ =
        CyclicComplexPairingR3.complexRoot l ∧
      characterField (fun x => (beta x : ℂ)) = cyclotomicField l := by
  classical
  letI : CommGroup (Subgroup.center N) :=
    { (inferInstance : Group (Subgroup.center N)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property (a : N)) }
  let Z := Subgroup.center N
  let L := Subgroup.zpowers a0
  let M := Z ⊔ L
  have hc : ∀ z : Z, ∀ x : L, Commute (z : N) (x : N) := by
    intro z x
    exact (Subgroup.mem_center_iff.mp z.property (x : N)).symm
  let e := FixedCoverCarrierLineR36.productEquiv Z L hc hd
  have hp : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    apply hnoncomm
    let f : Z × L →* N := M.subtype.comp e.toMonoidHom
    have hs : Function.Surjective f := by
      intro n
      have hn : n ∈ M := by rw [htop]; trivial
      obtain ⟨x,hx⟩ := e.surjective ⟨n,hn⟩
      exact ⟨x,congrArg Subtype.val hx⟩
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    calc
      f u * f v = f (u * v) := (map_mul f u v).symm
      _ = f (v * u) := congrArg f (isMulCommutative_iff.mp inferInstance u v)
      _ = f v * f u := map_mul f v u
  obtain ⟨lambda,hlambda,hlambdaField⟩ := E6CyclicSubgroupR38.prescribed_line a0 l hl ha0
  let beta : M →* ℂˣ := (rho.centralCharacter.coprod lambda).comp e.symm.toMonoidHom
  have he (v : Z × L) : beta (e v) = rho.centralCharacter v.1 * lambda v.2 := by
    simp only [beta,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply,MonoidHom.coprod_apply]
  refine ⟨hp,beta,?_,?_,?_⟩
  · intro z
    have hz : (Subgroup.inclusion (show Z ≤ M from le_sup_left) z : M) = e (z,1) := by
      apply Subtype.ext
      change (z : N) = (e (z,1) : N)
      simp only [e,FixedCoverCarrierLineR36.productEquiv_apply,OneMemClass.coe_one,mul_one]
    rw [hz,he,map_one,mul_one]
  · let g : L := ⟨a0,Subgroup.mem_zpowers a0⟩
    have hg : (⟨a0,Subgroup.mem_sup_right (Subgroup.mem_zpowers a0)⟩ : M) = e (1,g) := by
      apply Subtype.ext
      simp only [e,FixedCoverCarrierLineR36.productEquiv_apply,OneMemClass.coe_one,one_mul,g]
    rw [hg,he,map_one,one_mul]
    exact hlambda
  · have hf := characterField_comp_eq_of_surjective
      (fun x : Z × L => (rho.centralCharacter.coprod lambda x : ℂ)) e.symm e.symm.surjective
    change characterField ((fun x : Z × L => (rho.centralCharacter.coprod lambda x : ℂ)) ∘ e.symm) = _
    rw [hf,CyclicCarrierValueField.coprod_field,hlambdaField,
      FaithfulCyclicCharacterExtensionR12.faithful_field rho.centralCharacter hfaithful,hcard]
    exact sup_eq_right.mpr (cyclotomicField_le_of_dvd h3l)

end Feit.E6FaithfulCentralProductLineR54
