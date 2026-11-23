import Feit.CentralCocycleSubgroups
import Feit.CyclicQuotientActionExtension

/-! The original mixed-factor lower construction on the SAME central cover.
On B=L*Tdelta the lower line is twisted by the diagonal sign.  The cover
coefficient cancels this twist, giving actual invariance for the lifted
line.  The elementary cocycle values below are supplied by the retained
original quotient cocycle, not a matched-pair or extension premise. -/
noncomputable section
namespace Feit.E7MixedLowerCoverBaseR49
open CentralCocycleExtension

variable {A Z K : Type*} [Group A] [CommGroup Z] [CommGroup K]
  (N : Subgroup A) [N.Normal] (alpha : NormalizedCentralCocycle (A ⧸ N) Z)
  (B : Subgroup A) [B.Normal]

abbrev Base := lower N alpha B
instance baseNormal : (Base N alpha B).Normal := by
  change (B.comap (projection N alpha)).Normal
  infer_instance

abbrev lift (a : A) : Extension N alpha := ⟨1,a⟩

variable (iota : Z →* K) (beta : B →* K)
  (hzero : ∀ b : B, ∀ a : A,
    alpha (QuotientGroup.mk' N b.val) (QuotientGroup.mk' N a) = 1)

/-- A genuine line on the preimage of the SAME B. -/
def baseLine : Base N alpha B →* K where
  toFun x := iota x.val.scalar * beta ⟨x.val.base,x.property⟩
  map_one' := by
    change iota 1 * beta 1 = 1
    simp
  map_mul' x y := by
    change iota (x.val.scalar * y.val.scalar * alpha
      (QuotientGroup.mk' N x.val.base) (QuotientGroup.mk' N y.val.base)) *
      beta (⟨x.val.base,x.property⟩ * ⟨y.val.base,y.property⟩) = _
    rw [hzero ⟨x.val.base,x.property⟩,mul_one,map_mul,map_mul]
    ac_rfl

variable (h : A) (lambda : A →* Z)
  (hleft : ∀ b : B, alpha (QuotientGroup.mk' N h) (QuotientGroup.mk' N b.val) = lambda b.val)
  (hright : ∀ a : A, alpha (QuotientGroup.mk' N a) (QuotientGroup.mk' N h) = 1)

include hleft hright in
theorem lifted_conjugation (x : Base N alpha B) :
    conjugationAction (Base N alpha B) (lift N alpha h) x =
      ⟨⟨x.val.scalar * lambda x.val.base,
         (conjugationAction B h ⟨x.val.base,x.property⟩ : A)⟩,
        (conjugationAction B h ⟨x.val.base,x.property⟩).property⟩ := by
  apply Subtype.ext
  change lift N alpha h * x.val * (lift N alpha h)⁻¹ = _
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Extension.ext
  · change 1 * x.val.scalar * alpha (QuotientGroup.mk' N h)
        (QuotientGroup.mk' N x.val.base) =
      (x.val.scalar * lambda x.val.base) * 1 * alpha
        (QuotientGroup.mk' N (h*x.val.base*h⁻¹)) (QuotientGroup.mk' N h)
    rw [hleft ⟨x.val.base,x.property⟩,hright]
    simp
  · change h * x.val.base = (h*x.val.base*h⁻¹)*h
    group

include hleft hright in
theorem baseLine_invariant
    (htwist : ∀ b : B,
      beta (conjugationAction B h b) = (iota (lambda b.val))⁻¹ * beta b)
    (x : Base N alpha B) :
    baseLine N alpha B iota beta hzero
      (conjugationAction (Base N alpha B) (lift N alpha h) x) =
      baseLine N alpha B iota beta hzero x := by
  rw [lifted_conjugation N alpha B h lambda hleft hright]
  change iota (x.val.scalar * lambda x.val.base) *
    beta (conjugationAction B h ⟨x.val.base,x.property⟩) =
    iota x.val.scalar * beta ⟨x.val.base,x.property⟩
  rw [map_mul,htwist]
  simp only [mul_assoc,mul_inv_cancel_left]

include hright in
theorem lift_pow (n : ℕ) : (lift N alpha h) ^ n = lift N alpha (h^n) := by
  induction n with
  | zero => simp only [pow_zero]; rfl
  | succ n ih =>
      rw [pow_succ,ih]
      apply Extension.ext
      · change 1*1*alpha (QuotientGroup.mk' N (h^n)) (QuotientGroup.mk' N h) = 1
        rw [hright,one_mul,one_mul]
      · exact (pow_succ h n).symm

#check baseLine
#check lifted_conjugation
#check baseLine_invariant
#check lift_pow
end Feit.E7MixedLowerCoverBaseR49
