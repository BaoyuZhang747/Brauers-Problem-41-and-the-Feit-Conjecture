import Feit.VirtualFiberProductTransport

/-! Literal restriction of one common fibre product to a quotient actor
subgroup. The separately constructed upper/lower preimage fibre is proved
isomorphic to the actual full preimage in the SAME ambient fibre. Its two
normal kernel factors and their inclusion are retained exactly. This is the
actor-identification step needed before combining the two triality geometric
characters; no character correspondence or subgroup splitting is assumed. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDCommonFibrePreimagesR43
open VirtualFiberProduct
variable {A B E : Type} [Group A] [Group B] [Group E]
  (pA : A →* E) (pB : B →* E) (K : Subgroup E)

abbrev upper : Subgroup A := K.comap pA
abbrev lower : Subgroup B := K.comap pB

def upperProjection : upper pA K →* K :=
  (pA.comp (upper pA K).subtype).codRestrict K (fun x => x.property)

def lowerProjection : lower pB K →* K :=
  (pB.comp (lower pB K).subtype).codRestrict K (fun x => x.property)

abbrev fullPreimage : Subgroup (Ambient pA pB) := K.comap (projection pA pB)

/-- The target is an actual subgroup of the original common fibre. -/
def equivalence : Ambient (upperProjection pA K) (lowerProjection pB K) ≃*
    fullPreimage pA pB K where
  toFun x := ⟨⟨(x.val.1.val, x.val.2.val), by
    exact congrArg Subtype.val x.property⟩, x.val.1.property⟩
  invFun x := ⟨(⟨x.val.val.1, x.property⟩, ⟨x.val.val.2, by
      change pB x.val.val.2 ∈ K
      have hx : pA x.val.val.1 = pB x.val.val.2 := x.val.property
      rw [← hx]
      exact x.property⟩), by
    apply Subtype.ext
    exact x.val.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The kernel of the restricted upper projection is literally the original
upper kernel in its new subtype coordinates. -/
def upperKernel : pA.ker ≃* (upperProjection pA K).ker where
  toFun n := ⟨⟨n.val, by change pA n.val ∈ K; rw [n.property]; exact K.one_mem⟩, by
    apply Subtype.ext
    exact n.property⟩
  invFun n := ⟨n.val.val, congrArg Subtype.val n.property⟩
  left_inv n := rfl
  right_inv n := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' n m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

def lowerKernel : pB.ker ≃* (lowerProjection pB K).ker where
  toFun n := ⟨⟨n.val, by change pB n.val ∈ K; rw [n.property]; exact K.one_mem⟩, by
    apply Subtype.ext
    exact n.property⟩
  invFun n := ⟨n.val.val, congrArg Subtype.val n.property⟩
  left_inv n := rfl
  right_inv n := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_mul' n m := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The transported geometric restriction uses the SAME original n,m. -/
theorem normal_product (n : pA.ker) (m : pB.ker) :
    (equivalence pA pB K
      (normalInclusion (upperProjection pA K) (lowerProjection pB K)
        (upperKernel pA K n, lowerKernel pB K m)) : Ambient pA pB) =
      normalInclusion pA pB (n,m) := by
  apply Subtype.ext
  rfl

/-- Surjectivity of the original projections gives surjectivity onto the
actual quotient subgroup; no new image hypothesis is needed. -/
theorem upperProjection_surjective (hA : Function.Surjective pA) :
    Function.Surjective (upperProjection pA K) := by
  intro k
  obtain ⟨a, ha⟩ := hA k.val
  refine ⟨⟨a, ?_⟩, ?_⟩
  · change pA a ∈ K
    rw [ha]
    exact k.property
  · apply Subtype.ext
    exact ha

theorem lowerProjection_surjective (hB : Function.Surjective pB) :
    Function.Surjective (lowerProjection pB K) := by
  intro k
  obtain ⟨b, hb⟩ := hB k.val
  refine ⟨⟨b, ?_⟩, ?_⟩
  · change pB b ∈ K
    rw [hb]
    exact k.property
  · apply Subtype.ext
    exact hb

end Feit.EvenDCommonFibrePreimagesR43
