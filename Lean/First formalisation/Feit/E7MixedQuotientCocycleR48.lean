import Feit.CentralCocycleExtension
import Mathlib.Data.ZMod.Basic

/-! The mixed E7 factor on the SAME original quotient C2 x Cf (f even).
Only the original quotient equivalence and the involutive diagonal scalar
are inputs. The field-parity map, normalized cocycle and its inflation
formula are constructed. This does not assert projective multiplication,
original quotient recognition, or a whole matched-pair conclusion. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedQuotientCocycleR48

abbrev C2 := Multiplicative (ZMod 2)
abbrev Cf (f : ℕ) := Multiplicative (ZMod f)

variable {Z : Type*} [CommGroup Z]

private theorem parity_power_add (s : Z) (hs : s ^ 2 = 1) (a b : ZMod 2) :
    s ^ (a+b).val = s ^ a.val * s ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod (a.val+b.val) hs]

/-- The actual diagonal sign, with no primitive-root or nontriviality assumption. -/
def signHom (s : Z) (hs : s ^ 2 = 1) : C2 →* Z where
  toFun x := s ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := parity_power_add s hs x.toAdd y.toAdd

@[simp] theorem signHom_nat (s : Z) (hs : s ^ 2 = 1) (v : ℕ) :
    signHom s hs (Multiplicative.ofAdd (v : ZMod 2)) = s ^ v := by
  change s ^ (v : ZMod 2).val = s ^ v
  rw [ZMod.val_natCast, ← pow_eq_pow_mod v hs]

variable {E : Type*} [Group E]

/-- Bilinear diagonal-sign/field-parity factor; its cocycle law is derived. -/
def cocycle (lambda : E →* Z) (hsign : ∀ e, lambda e ^ 2 = 1)
    (parity : E →* C2) : NormalizedCentralCocycle E Z where
  toFun x y := lambda y ^ (parity x).toAdd.val
  one_left y := by simp
  one_right x := by simp
  cocycle x y z := by
    change lambda y ^ (parity x).toAdd.val *
      lambda z ^ (parity (x*y)).toAdd.val =
      lambda z ^ (parity y).toAdd.val * lambda (y*z) ^ (parity x).toAdd.val
    rw [map_mul parity, map_mul lambda]
    change lambda y ^ (parity x).toAdd.val *
      lambda z ^ ((parity x).toAdd+(parity y).toAdd).val = _
    rw [parity_power_add (lambda z) (hsign z), mul_pow]
    ac_rfl

theorem cocycle_value (lambda : E →* Z) (hsign : ∀ e, lambda e ^ 2 = 1)
    (parity : E →* C2) (x y : E) (k : ℕ)
    (hk : parity x = Multiplicative.ofAdd (k : ZMod 2)) :
    cocycle lambda hsign parity x y = lambda y ^ k := by
  change lambda y ^ (parity x).toAdd.val = _
  rw [hk]
  change lambda y ^ (k : ZMod 2).val = _
  rw [ZMod.val_natCast, ← pow_eq_pow_mod k (hsign y)]

variable (f : ℕ) (hf : 2 ∣ f) (e : E ≃* C2 × Cf f)

def diagonal : E →* C2 := (MonoidHom.fst C2 (Cf f)).comp e.toMonoidHom

def fieldParity : E →* C2 :=
  (ZMod.castHom hf (ZMod 2)).toAddMonoidHom.toMultiplicative.comp
    ((MonoidHom.snd C2 (Cf f)).comp e.toMonoidHom)

/-- Original quotient factor, constructed from the exact quotient model. -/
def originalCocycle (s : Z) (hs : s ^ 2 = 1) : NormalizedCentralCocycle E Z :=
  cocycle ((signHom s hs).comp (diagonal f e))
    (by
      intro x
      change (s ^ (diagonal f e x).toAdd.val) ^ 2 = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, hs, one_pow])
    (fieldParity f hf e)

include hf in
theorem fieldParity_coordinates (x : E) (k : ℕ)
    (hk : (e x).2 = Multiplicative.ofAdd (k : ZMod f)) :
    fieldParity f hf e x = Multiplicative.ofAdd (k : ZMod 2) := by
  change Multiplicative.ofAdd ((ZMod.castHom hf (ZMod 2)) (e x).2.toAdd) = _
  rw [hk]
  simp

theorem original_factor_value (s : Z) (hs : s ^ 2 = 1) (x y : E) (k : ℕ)
    (hk : (e x).2 = Multiplicative.ofAdd (k : ZMod f)) :
    originalCocycle f hf e s hs x y = signHom s hs ((e y).1) ^ k := by
  exact cocycle_value _ _ (fieldParity f hf e) x y k
    (fieldParity_coordinates f hf e x k hk)

theorem original_coordinate_value (s : Z) (hs : s ^ 2 = 1) (x y : E) (k v : ℕ)
    (hk : (e x).2 = Multiplicative.ofAdd (k : ZMod f))
    (hv : (e y).1 = Multiplicative.ofAdd (v : ZMod 2)) :
    originalCocycle f hf e s hs x y = s ^ (k*v) := by
  rw [original_factor_value f hf e s hs x y k hk, hv, signHom_nat, ← pow_mul,
    Nat.mul_comm v k]

/-- Inflation uses the SAME original quotient map. The equality is the
actual scalar formula required by the retained central-cover constructor. -/
theorem original_inflation_value {A : Type*} [Group A] (N : Subgroup A) [N.Normal]
    (model : (A ⧸ N) ≃* C2 × Cf f) (s : Z) (hs : s ^ 2 = 1)
    (a b : A) (k v : ℕ)
    (hk : (model (QuotientGroup.mk' N a)).2 = Multiplicative.ofAdd (k : ZMod f))
    (hv : (model (QuotientGroup.mk' N b)).1 = Multiplicative.ofAdd (v : ZMod 2)) :
    originalCocycle f hf model s hs (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) =
      s ^ (k*v) :=
  original_coordinate_value f hf model s hs _ _ k v hk hv

#check signHom
#check signHom_nat
#check cocycle
#check cocycle_value
#check diagonal
#check fieldParity
#check originalCocycle
#check fieldParity_coordinates
#check original_factor_value
#check original_coordinate_value
#check original_inflation_value

end Feit.E7MixedQuotientCocycleR48
