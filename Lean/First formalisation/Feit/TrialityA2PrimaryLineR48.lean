import Feit.TrialityCoprimeOriginalLowerR47
import Feit.TrialityCoprimeOriginalTransportR45

/-! Triality T4 even-f primary line. Here the manuscript supplies the actual
split primary lift phi^m with exact period/generator and original normalizer
membership. The retained lower equivalence is reused only under these
explicit hypotheses; no splitting is claimed for T3 or toral T5. The same
invariant original eta0 extends by value one on the complement. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2PrimaryLineR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityCoprimeOriginalTransportR45 TrialityCoprimeOriginalLowerR47

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))
  (hcover : N ⊔ H=⊤) (u : actualUpper N E) (huH : (u : A)∈H)
  (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
  (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)
  (eta : N.subgroupOf H →* ℂˣ)
  (hEta : ∀ c t, eta (torusOriginal N H E (lowerAction N H E u huH c t))=
    eta (torusOriginal N H E t))

local notation "TC" => actualTorus N H E
local notation "CC" => complement N E u
local notation "act" => lowerAction N H E u huH

def rawLine : TC ⋊[act] CC →* ℂˣ where
  toFun x := eta (torusOriginal N H E x.left)
  map_one' := by
    change eta (torusOriginal N H E 1)=1
    rw [map_one,map_one]
  map_mul' x y := by
    change eta (torusOriginal N H E (x.left*act x.right y.left))=_
    rw [map_mul,map_mul,hEta]

def lowerEquiv : TC ⋊[act] CC ≃* canonicalLower N H E hcover :=
  (originalLowerEquiv N H E u huH m hperiod horder hgen).trans
    (canonicalLowerEquiv N H E hcover)

def primaryLine : canonicalLower N H E hcover →* ℂˣ :=
  (rawLine N H E u huH eta hEta).comp
    (lowerEquiv N H E hcover u huH m hperiod horder hgen).symm.toMonoidHom

/-- The normal restriction is exactly the original eta0. -/
theorem primaryLine_normal (n : N.subgroupOf H) :
    primaryLine N H E hcover u huH m hperiod horder hgen eta hEta
      (Subgroup.inclusion (le_quotientPreimage (N.subgroupOf H)
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)) n)=eta n := by
  let t := (torusOriginal N H E).symm n
  let e := lowerEquiv N H E hcover u huH m hperiod horder hgen
  have he : e (SemidirectProduct.inl t)=
      Subgroup.inclusion (le_quotientPreimage (N.subgroupOf H)
        (E.comap (commonQuotientEquiv N H hcover).toMonoidHom)) n := by
    apply Subtype.ext
    apply Subtype.ext
    change (((t.val : actualNormal N E) : actualUpper N E) : A)*1=(n.val : A)
    rw [mul_one]
    rfl
  rw [← he]
  simp only [primaryLine,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    e,MulEquiv.symm_apply_apply]
  change eta (torusOriginal N H E ((torusOriginal N H E).symm n))=eta n
  rw [MulEquiv.apply_symm_apply]

/-- The constructed original line is trivial on the same primary actor. -/
theorem primaryLine_actor (c : CC) :
    primaryLine N H E hcover u huH m hperiod horder hgen eta hEta
      (lowerEquiv N H E hcover u huH m hperiod horder hgen (SemidirectProduct.inr c))=1 := by
  simp only [primaryLine,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  change eta (torusOriginal N H E 1)=1
  rw [map_one,map_one]

/-- No extra field is introduced by extending trivially on the actor. -/
theorem primaryLine_values (K : IntermediateField ℚ ℂ)
    (hvalues : ∀ n, (eta n : ℂ)∈K) (x : canonicalLower N H E hcover) :
    (primaryLine N H E hcover u huH m hperiod horder hgen eta hEta x : ℂ)∈K :=
  hvalues _

#check primaryLine
#check primaryLine_normal
#check primaryLine_actor
#check primaryLine_values
end Feit.TrialityA2PrimaryLineR48
