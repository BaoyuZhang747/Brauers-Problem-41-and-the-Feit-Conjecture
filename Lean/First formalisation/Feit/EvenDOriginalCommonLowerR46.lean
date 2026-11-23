import Feit.EvenDOriginalCommonNormalR46
import Feit.EvenDOriginalConjugatedSeriesR46

/-! The actual common Levi M is recovered inside the full lower stabilizer
from its original normalizer intersection. Independently conjugated branch
subgroups contain that whole intersection. Their constructed lower normal
coordinates agree with the literal conjugation M0 to M, which derives the
common lower character identification used by ordinary-series uniqueness.
No complement of full H or character-matching outcome is an input. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonLowerR46
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

variable {S : Type} [Group S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M)

def lowerPoint : M →* (fullNormal chi).subgroupOf H where
  toFun m := ⟨⟨inner chi m.val,by
    change m.val ∈ H.comap (inner chi)
    rw [hM]
    exact m.property⟩,⟨m.val,rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one (inner chi)
  map_mul' m n := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (inner chi) m.val n.val

theorem lowerPoint_bijective (hcentre : Subgroup.center S=⊥) :
    Function.Bijective (lowerPoint chi H M hM) := by
  constructor
  · intro m n he
    apply Subtype.ext
    apply EvenDOriginalCommonNormalR46.normalPoint_injective chi hcentre
    apply Subtype.ext
    exact congrArg (fun z : (fullNormal chi).subgroupOf H => z.val.val) he
  · intro n
    obtain ⟨s,hs⟩ := EvenDOriginalCommonNormalR46.normalPoint_surjective chi
      ⟨n.val.val,n.property⟩
    have hs' : inner chi s=n.val.val := congrArg Subtype.val hs
    have hm : s ∈ M := by
      rw [← hM]
      change inner chi s ∈ H
      rw [hs']
      exact n.val.property
    refine ⟨⟨s,hm⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hs'

def lowerEquiv (hcentre : Subgroup.center S=⊥) :
    M ≃* (fullNormal chi).subgroupOf H :=
  MulEquiv.ofBijective (lowerPoint chi H M hM)
    (lowerPoint_bijective chi H M hM hcentre)

@[simp] theorem lowerEquiv_val (hcentre : Subgroup.center S=⊥) (m : M) :
    (lowerEquiv chi H M hM hcentre m).val.val=inner chi m.val := rfl

include hM in
theorem original_common_proper (hproper : M ≠ ⊤) :
    fullNormal chi ⊓ H < fullNormal chi := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply hproper
  apply top_unique
  intro s _
  rw [← hM]
  have hn : inner chi s ∈ fullNormal chi := ⟨s,rfl⟩
  rw [← he] at hn
  exact hn.2

variable [Finite S] {B : Type} [Group B]
  (a : B →* MulAut S) (M0 : Subgroup S) (b : B →* MulAut M0)
  (hab : ∀ z m, (b z m : S)=a z m)
  (hchi : ∀ z s, chi (a z s)=chi s)
  (c : S) (hConj : M0.map (MulAut.conj c).toMonoidHom=M)

local notation "N0" => EvenDOriginalAmbientFibreR44.normal a
local notation "L0" => EvenDOriginalAmbientFibreR44.lower a M0 b hab
local notation "phi" => embedding a chi hchi c
local notation "N" => fullNormal chi
local notation "L" => Subgroup.map phi L0

include hM hConj in
/-- The conjugated branch contains every element of the original common
normal intersection, without assuming a splitting of full H. -/
theorem original_branch_contains_normal : N ⊓ H ≤ L := by
  intro x hx
  obtain ⟨s,hs⟩ := EvenDOriginalCommonNormalR46.normalPoint_surjective chi ⟨x,hx.1⟩
  have hs' : inner chi s=x := congrArg Subtype.val hs
  have hm : s ∈ M := by
    rw [← hM]
    change inner chi s ∈ H
    rw [hs']
    exact hx.2
  rw [← hConj] at hm
  obtain ⟨m,hm,he⟩ := Subgroup.mem_map.mp hm
  refine Subgroup.mem_map.mpr ⟨SemidirectProduct.inl m,hm,?_⟩
  rw [embedding_inl]
  change c*m*c⁻¹=s at he
  rw [he,hs']

variable (hcentre : Subgroup.center S=⊥)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)
  (hLH : (EvenDOriginalAmbientFibreR44.lower a M0 b hab).map (embedding a chi hchi c) ≤ H)

local notation "e0" => EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M0 b hab
local notation "em" => EvenDOriginalEmbeddedFibreR46.lowerNormalEquiv N0 L0 N phi
  (embedding_injective a chi hchi c hcentre houter) (original_normal_image a chi hchi c)
local notation "hN" => original_branch_contains_normal chi H M hM a M0 b hab hchi c hConj
local notation "eh" => EvenDOriginalCommonFibreTransportR46.normalEquiv N H L hLH hN
local notation "ec" => EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 M c hConj
local notation "eM" => lowerEquiv chi H M hM hcentre

/-- All three original lower normal embeddings agree with the actual
conjugator into M, as equality of elements of the SAME full lower subgroup. -/
theorem original_lower_coordinates (m : M0) : eh (em (e0 m))=eM (ec m) := by
  apply Subtype.ext
  apply Subtype.ext
  change phi (SemidirectProduct.inl m.val)=inner chi (c*m.val*c⁻¹)
  exact embedding_inl a chi hchi c m.val

/-- The lower character transported through the two actual ambient fibres
is the original conjugated Levi character. This equality is derived. -/
theorem original_lower_transport (theta : Irr M0) :
    pullbackIrr (eh).symm (pullbackIrr (em).symm (pullbackIrr (e0).symm theta))=
      pullbackIrr (eM).symm (pullbackIrr (ec).symm theta) := by
  apply Irr.ext
  intro n
  obtain ⟨m,rfl⟩ := (eM).surjective n
  obtain ⟨m0,rfl⟩ := (ec).surjective m
  rw [← original_lower_coordinates chi H M hM a M0 b hab hchi c hConj hcentre houter hLH]
  simp only [pullbackIrr_apply,MulEquiv.symm_apply_apply]
  rw [original_lower_coordinates chi H M hM a M0 b hab hchi c hConj hcentre houter hLH,
    MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

end Feit.EvenDOriginalCommonLowerR46
