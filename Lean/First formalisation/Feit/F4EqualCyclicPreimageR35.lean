import Feit.F4EqualJoinedUpperR35
import Feit.FixedFrobeniusRestrictionR6

/-! Literal positive cyclic coordinates for the original quotient preimage.
The cardinality is supplied by the already proved original period theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualCyclicPreimageR35
open CyclicAutomorphismAmbient CharacterExtensions

variable {S : Type} [Group S] [Finite S] (gamma : MulAut S) (d t : ℕ)
local notation "E" => Subgroup.zpowers (generator gamma ^ d)
local notation "B" => quotientPreimage (normal gamma) E

def cyclicGenerator : E := ⟨generator gamma ^ d, Subgroup.mem_zpowers _⟩

theorem cyclicGenerator_spans (x : E) :
    x ∈ Subgroup.zpowers (cyclicGenerator gamma d) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩

def cyclicEquiv (hcard : Nat.card E = t) : Multiplicative (ZMod t) ≃* E :=
  zmodMulEquivOfGenerator (cyclicGenerator_spans gamma d) hcard

theorem cyclicEquiv_generator (hcard : Nat.card E = t) :
    cyclicEquiv gamma d t hcard (Multiplicative.ofAdd 1) = cyclicGenerator gamma d :=
  zmodMulEquivOfGenerator_apply_ofAdd_one _ _

def quotientAction : E →* MulAut S :=
  (Subgroup.zpowers gamma).subtype.comp
    ((quotientEquiv gamma).toMonoidHom.comp (Subgroup.subtype E))

def cyclicAction (hcard : Nat.card E = t) : Multiplicative (ZMod t) →* MulAut S :=
  (quotientAction gamma d).comp (cyclicEquiv gamma d t hcard).toMonoidHom

theorem cyclicAction_generator (hcard : Nat.card E = t) :
    cyclicAction gamma d t hcard (Multiplicative.ofAdd 1) = gamma ^ d := by
  unfold cyclicAction
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, cyclicEquiv_generator]
  change ((quotientEquiv gamma) (generator gamma ^ d) : MulAut S) = gamma ^ d
  rw [map_pow, quotientEquiv_generator]
  rfl

/-- The action agrees with the positive cyclic action used by the raw scheme cycle. -/
theorem cyclicAction_eq (hcard : Nat.card E = t) (ht : 0 < t)
    (hpower : (gamma ^ d) ^ t = 1) :
    cyclicAction gamma d t hcard =
      FixedFrobeniusRestrictionR6.cyclicHom t (gamma ^ d) hpower := by
  letI : NeZero t := ⟨ht.ne'⟩
  apply MonoidHom.ext
  intro z
  have hz : Multiplicative.ofAdd (z.toAdd.val : ZMod t) = z :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val z.toAdd)
  rw [← hz, FixedFrobeniusRestrictionR6.cyclicHom_nat]
  have hn : Multiplicative.ofAdd (z.toAdd.val : ZMod t) =
      (Multiplicative.ofAdd (1 : ZMod t)) ^ z.toAdd.val := by
    simpa only [nsmul_eq_mul, mul_one] using
      (ofAdd_nsmul z.toAdd.val (1 : ZMod t))
  rw [hn, map_pow, cyclicAction_generator]

/-- Coordinates on the actual full preimage, preserving its original S coordinate. -/
def preimageEquiv (hcard : Nat.card E = t) :
    B ≃* S ⋊[cyclicAction gamma d t hcard] Multiplicative (ZMod t) where
  toFun x := ⟨x.val.left,
    (cyclicEquiv gamma d t hcard).symm (preimageMap (normal gamma) E x)⟩
  invFun x := ⟨⟨x.left, quotientEquiv gamma (cyclicEquiv gamma d t hcard x.right)⟩, by
    change QuotientGroup.mk' (normal gamma)
      (⟨x.left, quotientEquiv gamma (cyclicEquiv gamma d t hcard x.right)⟩ : Ambient gamma) ∈ E
    have he : QuotientGroup.mk' (normal gamma)
        (⟨x.left, quotientEquiv gamma (cyclicEquiv gamma d t hcard x.right)⟩ : Ambient gamma) =
        (cyclicEquiv gamma d t hcard x.right : Ambient gamma ⧸ normal gamma) := by
      apply (quotientEquiv gamma).injective
      rfl
    rw [he]
    exact (cyclicEquiv gamma d t hcard x.right).property⟩
  left_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · change quotientEquiv gamma
        ((cyclicEquiv gamma d t hcard)
          ((cyclicEquiv gamma d t hcard).symm (preimageMap (normal gamma) E x))) = x.val.right
      rw [MulEquiv.apply_symm_apply]
      rfl
  right_inv x := by
    apply SemidirectProduct.ext
    · rfl
    · apply (cyclicEquiv gamma d t hcard).injective
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      apply (quotientEquiv gamma).injective
      rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change x.val.left * ((x.val.right : MulAut S) y.val.left) =
        x.val.left * (quotientAction gamma d
          ((cyclicEquiv gamma d t hcard)
            ((cyclicEquiv gamma d t hcard).symm (preimageMap (normal gamma) E x)))) y.val.left
      rw [MulEquiv.apply_symm_apply]
      rfl
    · exact map_mul ((cyclicEquiv gamma d t hcard).symm.toMonoidHom.comp
        (preimageMap (normal gamma) E)) x y

@[simp] theorem preimageEquiv_left (hcard : Nat.card E = t) (x : B) :
    (preimageEquiv gamma d t hcard x).left = x.val.left := rfl

@[simp] theorem preimageEquiv_right (hcard : Nat.card E = t) (x : B) :
    (preimageEquiv gamma d t hcard x).right =
      (cyclicEquiv gamma d t hcard).symm (preimageMap (normal gamma) E x) := rfl

end Feit.F4EqualCyclicPreimageR35
