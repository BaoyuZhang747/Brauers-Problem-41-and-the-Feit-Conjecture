import Feit.E7OrderSixNonextensionR49
import Feit.E7MixedQuotientCocycleR48
import Feit.CoinducedAutomorphismTransportR13
import Mathlib.GroupTheory.SemidirectProduct

/-! Construct the original mixed quotient from D/S = C2 and the literal
positive field action. Its trivial action on D/S is the retained index-two
deduction. The product model, projection kernel, surjectivity and generator
coordinates are outputs, not a product-quotient source assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalQuotientModelR49
open E7MixedQuotientCocycleR48

local macro "retainedParentQuotientFixed" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Feit.E7OrderSixParentTwistR49
    `Feit.E7OrderSixParentTwistR49.quotient_fixed))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OrderSixParentTwistR49
    `Feit.E7OrderSixParentTwistR49.quotient_fixed
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact retained quotient-fixed helper"

variable {D : Type} [Group D] [Finite D]
  (S : Subgroup D) [S.Normal] (eD : D ⧸ S ≃* C2)
  (f : ℕ) (act : Cf f →* MulAut D)
  (hstable : ∀ c, S.map (act c).toMonoidHom=S)

abbrev Ambient := D ⋊[act] Cf f

include eD in
theorem original_index_two : Nat.card (D ⧸ S)=2 := by
  rw [Nat.card_congr eD.toEquiv]
  simp [C2,Nat.card_eq_fintype_card]

include eD hstable in
theorem original_action_quotient_fixed (c : Cf f) (d : D) :
    QuotientGroup.mk' S (act c d)=QuotientGroup.mk' S d := by
  let aS : MulAut S := CoinducedAutomorphismTransportR13.subgroupEquiv (act c) S S (hstable c)
  exact retainedParentQuotientFixed S (original_index_two S eD) (act c) aS (fun _ => rfl) d

def quotientMap : Ambient f act →* C2 × Cf f where
  toFun x := (eD (QuotientGroup.mk' S x.left),x.right)
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · change eD (QuotientGroup.mk' S (x.left*act x.right y.left))=
        eD (QuotientGroup.mk' S x.left)*eD (QuotientGroup.mk' S y.left)
      rw [map_mul,original_action_quotient_fixed S eD f act hstable,map_mul]
    · rfl

@[simp] theorem quotientMap_apply (x : Ambient f act) :
    quotientMap S eD f act hstable x=(eD (QuotientGroup.mk' S x.left),x.right) := rfl

@[simp] theorem quotientMap_inl (d : D) :
    quotientMap S eD f act hstable (SemidirectProduct.inl d)=
      (eD (QuotientGroup.mk' S d),1) := rfl

@[simp] theorem quotientMap_inr (c : Cf f) :
    quotientMap S eD f act hstable (SemidirectProduct.inr c)=(1,c) := by
  change (eD (QuotientGroup.mk' S 1),c)=(1,c)
  rw [map_one,map_one]

theorem quotientMap_surjective : Function.Surjective (quotientMap S eD f act hstable) := by
  rintro ⟨a,c⟩
  obtain ⟨d,hd⟩ := QuotientGroup.mk'_surjective S (eD.symm a)
  refine ⟨⟨d,c⟩,?_⟩
  change (eD (QuotientGroup.mk' S d),c)=(a,c)
  rw [hd,eD.apply_symm_apply]

/-- The kernel is the literal original S embedded in the semidirect product. -/
theorem quotientMap_kernel :
    (quotientMap S eD f act hstable).ker=
      S.map (SemidirectProduct.inl : D →* Ambient f act) := by
  ext x
  constructor
  · intro hx
    change (eD (QuotientGroup.mk' S x.left),x.right)=(1,1) at hx
    have hr : x.right=1 := congrArg Prod.snd hx
    have hl : QuotientGroup.mk' S x.left=1 := eD.injective
      ((congrArg Prod.fst hx).trans (map_one eD).symm)
    refine ⟨x.left,(QuotientGroup.eq_one_iff x.left).mp hl,?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hr.symm
  · rintro ⟨d,hd,rfl⟩
    change (eD (QuotientGroup.mk' S d),1)=(1,1)
    have he : QuotientGroup.mk' S d=1 := (QuotientGroup.eq_one_iff d).mpr hd
    rw [he,map_one]

abbrev normal : Subgroup (Ambient f act) := (quotientMap S eD f act hstable).ker

def quotientEquiv : Ambient f act ⧸ normal S eD f act hstable ≃* C2 × Cf f :=
  QuotientGroup.quotientKerEquivOfSurjective (quotientMap S eD f act hstable)
    (quotientMap_surjective S eD f act hstable)

@[simp] theorem quotientEquiv_mk (x : Ambient f act) :
    quotientEquiv S eD f act hstable (QuotientGroup.mk' (normal S eD f act hstable) x)=
      (eD (QuotientGroup.mk' S x.left),x.right) := rfl

/-- Transport only the structural equality naming the same original S. -/
def originalQuotientEquiv (N : Subgroup (Ambient f act)) [N.Normal]
    (hN : N=S.map (SemidirectProduct.inl : D →* Ambient f act)) :
    Ambient f act ⧸ N ≃* C2 × Cf f :=
  (QuotientGroup.quotientMulEquivOfEq
    (hN.trans (quotientMap_kernel S eD f act hstable).symm)).trans
      (quotientEquiv S eD f act hstable)

@[simp] theorem originalQuotientEquiv_mk
    (N : Subgroup (Ambient f act)) [N.Normal]
    (hN : N=S.map (SemidirectProduct.inl : D →* Ambient f act)) (x : Ambient f act) :
    originalQuotientEquiv S eD f act hstable N hN (QuotientGroup.mk' N x)=
      (eD (QuotientGroup.mk' S x.left),x.right) := rfl

theorem original_field_coordinates
    (N : Subgroup (Ambient f act)) [N.Normal]
    (hN : N=S.map (SemidirectProduct.inl : D →* Ambient f act)) (c : Cf f) :
    originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N (SemidirectProduct.inr c))=(1,c) := by
  rw [originalQuotientEquiv_mk]
  change (eD (QuotientGroup.mk' S 1),c)=(1,c)
  rw [map_one,map_one]

theorem original_diagonal_value (delta : D) (hdelta : delta ∉ S) :
    eD (QuotientGroup.mk' S delta)=Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : eD (QuotientGroup.mk' S delta)≠1 := by
    intro he
    exact hdelta ((QuotientGroup.eq_one_iff delta).mp
      (eD.injective (he.trans (map_one eD).symm)))
  have hc : Nat.card C2=2 := by simp [C2,Nat.card_eq_fintype_card]
  obtain ⟨z,_hz,hu⟩ := (Nat.card_eq_two_iff' (1 : C2)).mp hc
  have hg : (Multiplicative.ofAdd (1 : ZMod 2) : C2)≠1 := by decide
  exact (hu _ hx).trans (hu _ hg).symm

theorem original_diagonal_coordinates
    (N : Subgroup (Ambient f act)) [N.Normal]
    (hN : N=S.map (SemidirectProduct.inl : D →* Ambient f act))
    (delta : D) (hdelta : delta ∉ S) :
    originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N (SemidirectProduct.inl delta))=
        (Multiplicative.ofAdd (1 : ZMod 2),1) := by
  rw [originalQuotientEquiv_mk]
  exact Prod.ext (original_diagonal_value S eD delta hdelta) rfl

set_option pp.maxSteps 20000 in
#check originalQuotientEquiv
set_option pp.maxSteps 20000 in
#check original_field_coordinates
set_option pp.maxSteps 20000 in
#check original_diagonal_coordinates
end Feit.E7MixedOriginalQuotientModelR49
