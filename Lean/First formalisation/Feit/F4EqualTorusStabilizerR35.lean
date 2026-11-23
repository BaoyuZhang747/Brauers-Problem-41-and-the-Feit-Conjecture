import Feit.MultiplicityOneSelectionR6
import Feit.F4EqualJoinedUpperR35
import Feit.FixedFrobeniusRestrictionR6
import Mathlib.GroupTheory.SemidirectProduct

/-! The actual torus kernel and stabilizer map in the finite raw-Lang carrier.
The only character invariance input is invariance under the positive torus
automorphism; full semidirect invariance and the stabilizer lift are derived. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualTorusStabilizerR35

variable {S M K : Type} [Group S] [CommGroup M] [Group K]
  (a : K →* MulAut S) (b : K →* MulAut M)

def productAction : K →* MulAut (S × M) where
  toFun k := (a k).prodCongr (b k)
  map_one' := by ext x <;> simp [MulEquiv.prodCongr]
  map_mul' k l := by ext x <;> simp [MulEquiv.prodCongr]

abbrev Carrier := (S × M) ⋊[productAction a b] K

instance finiteCarrier [Finite S] [Finite M] [Finite K] : Finite (Carrier a b) :=
  Finite.of_equiv ((S × M) × K) SemidirectProduct.equivProd.symm

/-- Forgetting the torus coordinate gives the original ordinary-action carrier. -/
def projection : Carrier a b →* S ⋊[a] K where
  toFun x := ⟨x.left.1, x.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def embed : (S ⋊[a] K) →* Carrier a b where
  toFun x := ⟨(x.left, 1), x.right⟩
  map_one' := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · rfl
      · change (1 : M) = 1 * b x.right 1
        simp
    · rfl

@[simp] theorem projection_embed (x : S ⋊[a] K) : projection a b (embed a b x) = x := rfl

def torus : Subgroup (Carrier a b) := (projection a b).ker
instance normalTorus : (torus a b).Normal := MonoidHom.normal_ker _

/-- This is the literal embedded second direct factor. -/
def torusEquiv : M ≃* torus a b where
  toFun m := ⟨⟨(1, m), 1⟩, rfl⟩
  invFun x := x.val.left.2
  left_inv _ := rfl
  right_inv x := by
    have h : projection a b x.val = 1 := x.property
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply Prod.ext
      · exact (congrArg SemidirectProduct.left h).symm
      · rfl
    · exact (congrArg SemidirectProduct.right h).symm
  map_mul' m n := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply Prod.ext
      · change (1 : S) = 1 * a 1 1
        simp
      · change m * n = m * b 1 n
        simp
    · change (1 : K) = 1 * 1
      simp

@[simp] theorem torusEquiv_val (m : M) :
    (torusEquiv a b m : Carrier a b) = SemidirectProduct.inl (1, m) := rfl

theorem torus_conjugation (x : Carrier a b) (m : torus a b) :
    (torusEquiv a b).symm (conjugationAction (torus a b) x m) =
      b x.right ((torusEquiv a b).symm m) := by
  have hr : m.val.right = 1 :=
    congrArg SemidirectProduct.right (show projection a b m.val = 1 from m.property)
  change x.left.2 * b x.right m.val.left.2 *
      b (x.right * m.val.right) (b x.right⁻¹ x.left.2⁻¹) = b x.right m.val.left.2
  rw [hr, mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  simp [mul_comm, mul_left_comm, mul_assoc]

variable [Finite S] [Finite M] [Finite K] (theta : Irr M)

def torusCharacter : Irr (torus a b) :=
  VirtualFiberProduct.pullbackIrr (torusEquiv a b).symm theta

@[simp] theorem torusCharacter_apply (m : torus a b) :
    torusCharacter a b theta m = theta ((torusEquiv a b).symm m) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

theorem torusCharacter_invariant
    (htheta : ∀ k : K, ∀ m : M, theta (b k m) = theta m)
    (x : Carrier a b) (m : torus a b) :
    torusCharacter a b theta (conjugationAction (torus a b) x m) =
      torusCharacter a b theta m := by
  rw [torusCharacter_apply, torus_conjugation, torusCharacter_apply]
  exact htheta x.right _

/-- The map into the actual isotypic stabilizer is constructed, not supplied. -/
def stabilizerMap
    (htheta : ∀ k : K, ∀ m : M, theta (b k m) = theta m) :
    (S ⋊[a] K) →* IsotypicStabilizerTraceR2.stabilizer (torus a b)
      (torusCharacter a b theta) :=
  (MultiplicityOneSelectionR6.ambientLift (torus a b) (torusCharacter a b theta)
    (torusCharacter_invariant a b theta htheta)).comp (embed a b)

@[simp] theorem inclusion_stabilizerMap
    (htheta : ∀ k : K, ∀ m : M, theta (b k m) = theta m) (x : S ⋊[a] K) :
    IsotypicStabilizerTraceR2.inclusion (torus a b) (torusCharacter a b theta)
      (stabilizerMap a b theta htheta x) = embed a b x := rfl

theorem torusCharacter_degree : (torusCharacter a b theta).degree = theta.degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

theorem torusCharacter_field : (torusCharacter a b theta).field = theta.field := by
  simp [torusCharacter, VirtualFiberProduct.pullbackIrr]

/-- Positive-generator invariance supplies every cyclic torus invariance input. -/
theorem cyclic_invariance (t : ℕ) (ht : 0 < t) (delta : MulAut M)
    (hpower : delta ^ t = 1) (hdelta : ∀ m : M, theta (delta m) = theta m) :
    ∀ z : Multiplicative (ZMod t), ∀ m : M,
      theta (FixedFrobeniusRestrictionR6.cyclicHom t delta hpower z m) = theta m := by
  letI : NeZero t := ⟨ht.ne'⟩
  have hn (n : ℕ) (m : M) : theta ((delta ^ n) m) = theta m := by
    induction n generalizing m with
    | zero => rfl
    | succ n ih =>
        change theta ((delta ^ n) (delta m)) = theta m
        rw [ih, hdelta]
  intro z m
  have hz : Multiplicative.ofAdd (z.toAdd.val : ZMod t) = z :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val z.toAdd)
  rw [← hz, FixedFrobeniusRestrictionR6.cyclicHom_nat]
  exact hn _ _

end Feit.F4EqualTorusStabilizerR35
