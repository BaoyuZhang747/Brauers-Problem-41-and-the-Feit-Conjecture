import Feit.E8OriginalCanonicalPrincipalFamilyR57
import Feit.OrdinaryExternalProductActionsR6

/-! The original positive generator acts on the SAME canonical family through
the actual paired-isogeny Jordan square, SAME cover map and SAME product chart.
The two factor maps fix actual type-A unipotent characters. Their literal
trace equations force the two partition labels to swap; label covariance
and the final family are not input premises.

The canonical source is Cabanes--Spath Theorem3.1 at the original connected-
centre E8 model, with its paired-map and inverse-pullback conventions checked.
The forward evaluation form hJ below is precisely the inverse-pullback square
evaluated at beta h. Its original applicability, positive generator, actual
parameter correction and cover/chart identifications remain explicit. No
finite-point surjectivity of q, chosen Carter-generator identification from
Corollary3.3 up to inner, or new Jordan-map existence is inferred. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalCanonicalGeneratorR57
open Representation PartitionJordanStringsR3
open E8OriginalCanonicalPrincipalFamilyR57

variable {G H C A : Type} [Group G] [Group H] [Group C] [Group A] [Finite A]
  (E : Set (Irr G)) (UH : Set (Irr H)) (UC : Set (Irr C)) (UA : Set (Irr A))
  (J : E ≃ UH) (cover : UH ≃ UC) (product : UC ≃ UA × UA)
  (partitions : UA ≃ PartitionOf 5)
  (q : C →* H) (e : C ≃* A × A)
  (hcover : ∀ (u : UH) (c : C), (cover u).val c = u.val (q c))
  (hproduct : ∀ (u : UC) (c : C), u.val c =
    (product u).1.val (e c).1 * (product u).2.val (e c).2)
  (a : MulAut G) (beta : MulAut H) (gamma : MulAut C)
  (a1 a2 : MulAut A)
  (hstable : ∀ chi : E, Irr.automorphism a chi.val ∈ E)
  (hJ : ∀ (chi : E) (h : H),
    (J ⟨Irr.automorphism a chi.val, hstable chi⟩).val (beta h) = (J chi).val h)
  (hq : ∀ c : C, q (gamma c) = beta (q c))
  (hchart : ∀ c : C, e (gamma c) = (a1 (e c).2, a2 (e c).1))
  (hfix1 : ∀ (u : UA) (x : A), u.val (a1 x) = u.val x)
  (hfix2 : ∀ (u : UA) (x : A), u.val (a2 x) = u.val x)

include hcover hproduct hJ hq hchart hfix1 hfix2 in
private theorem label_swap (chi : E) :
    labelEquiv E UH UC UA J cover product partitions
        ⟨Irr.automorphism a chi.val, hstable chi⟩ =
      (labelEquiv E UH UC UA J cover product partitions chi).swap := by
  let chi' : E := ⟨Irr.automorphism a chi.val, hstable chi⟩
  let u := cover (J chi)
  let v := cover (J chi')
  have htrace (c : C) : v.val (gamma c) = u.val c := by
    calc
      v.val (gamma c) = (J chi').val (q (gamma c)) := hcover (J chi') (gamma c)
      _ = (J chi').val (beta (q c)) := congrArg (fun h => (J chi').val h) (hq c)
      _ = (J chi).val (q c) := hJ chi (q c)
      _ = u.val c := (hcover (J chi) c).symm
  have he : OrdinaryExternalProductIrrR6.product (product v).2.val (product v).1.val =
      OrdinaryExternalProductIrrR6.product (product u).1.val (product u).2.val := by
    apply Irr.ext
    rintro ⟨x,y⟩
    have ht := htrace (e.symm (x,y))
    rw [hproduct, hproduct, hchart, e.apply_symm_apply] at ht
    change (product v).1.val (a1 y) * (product v).2.val (a2 x) =
      (product u).1.val x * (product u).2.val y at ht
    rw [hfix1, hfix2] at ht
    simpa only [OrdinaryExternalProductIrrR6.product_apply, mul_comm] using ht
  have hp := (OrdinaryExternalProductActionsR6.product_eq_iff
    (product v).2.val (product u).1.val (product v).1.val (product u).2.val).mp he
  have h1 : (product v).1 = (product u).2 := Subtype.ext hp.2
  have h2 : (product v).2 = (product u).1 := Subtype.ext hp.1
  change (partitions (product v).1, partitions (product v).2) =
    (partitions (product u).2, partitions (product u).1)
  exact Prod.ext (congrArg partitions h1) (congrArg partitions h2)

include hcover hproduct hJ hq hchart hfix1 hfix2 in
/-- The SAME constructed ordinary family has the derived generator action. -/
theorem original_generator_swap (pair : PartitionOf 5 × PartitionOf 5) :
    Irr.automorphism a (characters E UH UC UA J cover product partitions pair) =
      characters E UH UC UA J cover product partitions pair.swap := by
  let chi := (labelEquiv E UH UC UA J cover product partitions).symm pair
  have hl := label_swap E UH UC UA J cover product partitions q e hcover hproduct
    a beta gamma a1 a2 hstable hJ hq hchart hfix1 hfix2 chi
  have he : (⟨Irr.automorphism a chi.val, hstable chi⟩ : E) =
      (labelEquiv E UH UC UA J cover product partitions).symm pair.swap := by
    apply (labelEquiv E UH UC UA J cover product partitions).injective
    simpa only [chi, Equiv.apply_symm_apply] using hl
  exact congrArg Subtype.val he

include hcover hproduct hJ hq hchart hfix1 hfix2 in
/-- Positive evaluation fixes exactly the equal-label characters. -/
theorem original_generator_fixed_iff (pair : PartitionOf 5 × PartitionOf 5) :
    (∀ g : G, characters E UH UC UA J cover product partitions pair (a g) =
      characters E UH UC UA J cover product partitions pair g) ↔ pair.1 = pair.2 := by
  have hs := original_generator_swap E UH UC UA J cover product partitions q e
    hcover hproduct a beta gamma a1 a2 hstable hJ hq hchart hfix1 hfix2 pair
  have hi := (original_family E UH UC UA J cover product partitions).2.1
  constructor
  · intro h
    have hf := (Irr.automorphism_eq_self_iff a
      (characters E UH UC UA J cover product partitions pair)).mpr h
    have he : pair.swap = pair := hi (hs.symm.trans hf)
    exact congrArg Prod.snd he
  · intro h
    apply (Irr.automorphism_eq_self_iff a
      (characters E UH UC UA J cover product partitions pair)).mp
    have he : pair.swap = pair := Prod.ext h.symm h
    exact hs.trans (congrArg (characters E UH UC UA J cover product partitions) he)

end Feit.E8OriginalCanonicalGeneratorR57
