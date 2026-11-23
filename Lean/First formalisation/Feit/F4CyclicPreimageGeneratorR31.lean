import Feit.F4CyclicPrimaryFactorsR31
import Feit.G2PlusEvenFixedSubgroupR30

/-! The canonical generator on the literal two-part preimage of the SAME
original semidirect product. The existing generic preimage, internal normal
subgroup, normal equivalence and pure lift are reused without reconstruction.
No alternative ambient or chosen cyclic complement is introduced. -/

noncomputable section
namespace Feit.F4CyclicPreimageGeneratorR31
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CharacterExtensions G2PlusEvenFixedSubgroupR30 F4CyclicPrimaryFactorsR31

variable {G : Type*} [Group G] [Finite G] (phi : MulAut G) (b : ℕ)

def quotientGenerator : preimage phi b ⧸ normalInPreimage phi b :=
  QuotientGroup.mk' (normalInPreimage phi b) (outerLift phi b)

theorem outerLift_val : (outerLift phi b : Ambient phi) = generatorElement phi ^ b := by
  change SemidirectProduct.inr (generatorAut phi ^ b) =
    (SemidirectProduct.inr (generatorAut phi)) ^ b
  exact map_pow _ _ _

theorem quotientGenerator_image :
    (preimageQuotientEquiv (normal phi) (outerSubgroup phi b)
      (quotientGenerator phi b) : Ambient phi ⧸ normal phi) = generator phi ^ b := by
  change QuotientGroup.mk' (normal phi)
    (SemidirectProduct.inr (generatorAut phi ^ b)) = generator phi ^ b
  simp only [map_pow, generator]

theorem quotientGenerator_spans : Subgroup.zpowers (quotientGenerator phi b) = ⊤ := by
  let e := preimageQuotientEquiv (normal phi) (outerSubgroup phi b)
  have he : e (quotientGenerator phi b) =
      (⟨generator phi ^ b, Subgroup.mem_zpowers _⟩ : outerSubgroup phi b) :=
    Subtype.ext (quotientGenerator_image phi b)
  apply top_unique
  intro q _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (e q).property
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨k, e.injective ?_⟩
  rw [map_zpow, he]
  exact Subtype.ext hk

theorem quotientGenerator_order (f a : ℕ) (hf : f = 2 ^ a * b)
    (hb : Odd b) (hphi : orderOf phi = 2 * f) :
    orderOf (quotientGenerator phi b) = 2 ^ (a + 1) := by
  let e := preimageQuotientEquiv (normal phi) (outerSubgroup phi b)
  have ho : orderOf (generator phi) = 2 ^ (a + 1) * b :=
    (generator_order phi).trans (hphi.trans (factor_order f a b hf))
  calc
    orderOf (quotientGenerator phi b) = orderOf (e (quotientGenerator phi b)) :=
      (e.orderOf_eq _).symm
    _ = orderOf ((e (quotientGenerator phi b) : outerSubgroup phi b) :
        Ambient phi ⧸ normal phi) := (Subgroup.orderOf_coe _).symm
    _ = orderOf (generator phi ^ b) := congrArg orderOf (quotientGenerator_image phi b)
    _ = 2 ^ (a + 1) := two_order (generator phi) a b hb ho

theorem outerLift_power (f a : ℕ) (hf : f = 2 ^ a * b)
    (hphi : orderOf phi = 2 * f) :
    outerLift phi b ^ (2 ^ (a + 1)) = 1 := by
  apply Subtype.ext
  change (outerLift phi b : Ambient phi) ^ (2 ^ (a + 1)) = 1
  rw [outerLift_val]
  exact original_two_power phi f a b hf hphi

theorem original_generator_data (f a : ℕ) (hf : f = 2 ^ a * b)
    (hb : Odd b) (hphi : orderOf phi = 2 * f) :
    0 < 2 ^ (a + 1) ∧
    orderOf (QuotientGroup.mk' (normalInPreimage phi b) (outerLift phi b)) =
      2 ^ (a + 1) ∧
    Subgroup.zpowers (QuotientGroup.mk' (normalInPreimage phi b) (outerLift phi b)) = ⊤ ∧
    outerLift phi b ^ (2 ^ (a + 1)) = 1 :=
  ⟨pow_pos (by decide) _, quotientGenerator_order phi b f a hf hb hphi,
    quotientGenerator_spans phi b, outerLift_power phi b f a hf hphi⟩

end Feit.F4CyclicPreimageGeneratorR31
