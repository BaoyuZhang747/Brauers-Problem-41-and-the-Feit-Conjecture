import Feit.CyclicQuotientActionExtension

/-!
The literal Lang-to-carrier calculation used in `e7_carriers.tex:64–75`
and `b3_small_rank.tex:68–77`. The Lang witness is an actual element,
and the power relation is derived, including its conjugation when the
witness is not in a commutative torus. This does not supply an algebraic
group, Lang's surjectivity theorem, or any Lie-family carrier existence.
-/

noncomputable section
namespace Feit.LangNormCarrier

variable {X : Type*} [Group X] (F : X →* X)

/-- Ordered norm; no commutativity of the ambient group is required. -/
def twistedProduct (g : X) : ℕ → X
  | 0 => 1
  | n + 1 => twistedProduct g n * F^[n] g

/-- The literal element used in the source. -/
def lift (b : X) : X := b * (F b)⁻¹

theorem twistedProduct_lift (b : X) (n : ℕ) :
    twistedProduct F (lift F b) n = b * (F^[n] b)⁻¹ := by
  induction n with
  | zero => simp [twistedProduct]
  | succ n ih =>
    rw [twistedProduct, ih, lift, iterate_map_mul, iterate_map_inv]
    rw [Function.iterate_succ_apply]
    simp [mul_assoc]

variable (f : ℕ) (b d : X) (hLang : b⁻¹ * F^[f] b = d⁻¹)

include hLang in
theorem iterate_witness : F^[f] b = b * d⁻¹ := by
  calc
    F^[f] b = b * (b⁻¹ * F^[f] b) := by simp
    _ = b * d⁻¹ := by rw [hLang]

include hLang in
/-- The norm is the conjugate of the prescribed Lang value. -/
theorem norm_lift : twistedProduct F (lift F b) f = b * d * b⁻¹ := by
  rw [twistedProduct_lift, iterate_witness F f b d hLang]
  simp [mul_inv_rev, mul_assoc]

include hLang in
theorem norm_lift_of_commute (hbd : Commute b d) :
    twistedProduct F (lift F b) f = d := by
  rw [norm_lift F f b d hLang, hbd.eq]
  simp [mul_assoc]

include hLang in
/-- An F-fixed Lang value makes the lift F^f-fixed. -/
theorem lift_fixed (hd : F d = d) : F^[f] (lift F b) = lift F b := by
  have hcomm : F^[f] (F b) = F (F^[f] b) :=
    (Function.iterate_succ_apply F f b).symm.trans
      (Function.iterate_succ_apply' F f b)
  rw [lift, iterate_map_mul, iterate_map_inv, hcomm,
    iterate_witness F f b d hLang, map_mul, map_inv, hd]
  simp [mul_inv_rev, mul_assoc]

/-- Conjugating an F-fixed element by the Lang witness makes it fixed
under the combined inner/F action of the constructed lift. -/
theorem lift_conjugates_fixed (b x : X) (hx : F x = x) :
    lift F b * F (b * x * b⁻¹) * (lift F b)⁻¹ = b * x * b⁻¹ := by
  simp [lift, map_mul, map_inv, hx, mul_inv_rev, mul_assoc]

include hLang in
theorem conjugate_fixed (x : X) (hx : F x = x) (hdx : Commute d x) :
    F^[f] (b * x * b⁻¹) = b * x * b⁻¹ := by
  have hxf : F^[f] x = x := Function.IsFixedPt.iterate hx f
  rw [iterate_map_mul, iterate_map_mul, iterate_map_inv,
    iterate_witness F f b d hLang, hxf]
  have h := hdx.inv_left.eq
  simp only [mul_inv_rev, inv_inv]
  calc
    b * d⁻¹ * x * (d * b⁻¹) = b * (d⁻¹ * x) * d * b⁻¹ := by simp [mul_assoc]
    _ = b * (x * d⁻¹) * d * b⁻¹ := by rw [h]
    _ = b * x * b⁻¹ := by simp [mul_assoc]

section Semidirect

variable {N Q : Type*} [Group N] [Group Q]
    (action : Q →* MulAut N) (i : N →* X) (φ : Q)
    (hcompat : ∀ n : N, i (action φ n) = F (i n))

include hcompat in
theorem action_power (n : N) (k : ℕ) :
    i (action (φ ^ k) n) = F^[k] (i n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul]
    change i (action φ (action (φ ^ k) n)) = _
    rw [hcompat, ih, Function.iterate_succ_apply']

include hcompat in
theorem semidirect_power_left (g : N) (k : ℕ) :
    i (((⟨g, φ⟩ : N ⋊[action] Q) ^ k).left) =
      twistedProduct F (i g) k := by
  induction k with
  | zero => simp [twistedProduct]
  | succ k ih =>
    rw [pow_succ, SemidirectProduct.mul_left, map_mul, ih, twistedProduct]
    congr 1
    have hr : ((⟨g, φ⟩ : N ⋊[action] Q) ^ k).right = φ ^ k :=
      map_pow (SemidirectProduct.rightHom : N ⋊[action] Q →* Q) _ _
    rw [hr]
    exact action_power F action i φ hcompat g k

include hLang hcompat in
/-- The exact power of the semidirect lift, expressed under the actual
normal-group embedding. It retains the conjugated Lang value. -/
theorem semidirect_power (g : N) (hg : i g = lift F b) (hφ : φ ^ f = 1) :
    i (((⟨g, φ⟩ : N ⋊[action] Q) ^ f).left) = b * d * b⁻¹ ∧
      ((⟨g, φ⟩ : N ⋊[action] Q) ^ f).right = 1 := by
  constructor
  · rw [semidirect_power_left F action i φ hcompat, hg]
    exact norm_lift F f b d hLang
  · change SemidirectProduct.rightHom ((⟨g, φ⟩ : N ⋊[action] Q) ^ f) = 1
    rw [map_pow]
    exact hφ

end Semidirect
end Feit.LangNormCarrier
