import Feit.CyclicNormSplitQuotient
import Feit.CyclicNormCarrierGalois
import Feit.CyclotomicStandardRoots

/-! The stated carrier hypotheses for one index, and the resulting actual
linear character. The nonsplit power relation and the source's literal
exponential root convention are retained. -/

noncomputable section
namespace Feit.CyclicNormMatching

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (φ : A) (a B m p : ℕ) [NeZero B] [NeZero p]

structure Candidate (j : Fin (2 ^ a)) where
  subgroup : Subgroup A
  proper : subgroup < N
  beta : subgroup →* ℂˣ
  field : characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p)
  central : subgroup
  lift : A
  lift_quotient : QuotientGroup.mk' N lift = QuotientGroup.mk' N φ
  lift_centralizes : lift ∈ Subgroup.centralizer (subgroup : Set A)
  power : lift ^ (2 ^ a * m) = (central : A) ^ (m * (j : ℕ))
  beta_central : (beta central : ℂ) = CanonicalCyclicExtension.primitiveRoot B
  centralizer_le : Subgroup.centralizer (N : Set A) ≤ subgroup

namespace Candidate
variable {N φ a B m p} {j : Fin (2 ^ a)} (D : Candidate N φ a B m p j)
    (hcomp : N.IsComplement' (Subgroup.zpowers φ)) (horder : orderOf φ = 2 ^ a * m)

include hcomp horder

theorem period : CyclicNormCarrier.period N D.lift = 2 ^ a * m :=
  (CyclicNormCarrier.period_eq_of_same_quotient N φ hcomp D.lift D.lift_quotient).trans horder

theorem power_mem : D.lift ^ CyclicNormCarrier.period N D.lift ∈ D.subgroup := by
  rw [D.period hcomp horder, D.power]
  exact D.subgroup.pow_mem D.central.property _

def value (_D : Candidate N φ a B m p j) : cyclotomicClosureˣ :=
  Units.mk0 (CanonicalCyclicExtension.primitiveRoot (B * 2 ^ a) ^ (j : ℕ))
    (pow_ne_zero _ ((CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a)).ne_zero
      (NeZero.ne (B * 2 ^ a))))

theorem value_power :
    Units.map cyclotomicClosure.subtype.toMonoidHom D.value ^ CyclicNormCarrier.period N D.lift =
      D.beta ⟨D.lift ^ CyclicNormCarrier.period N D.lift, D.power_mem hcomp horder⟩ := by
  apply Units.ext
  have hsub : (⟨D.lift ^ CyclicNormCarrier.period N D.lift, D.power_mem hcomp horder⟩ : D.subgroup) =
      D.central ^ (m * (j : ℕ)) := by
    apply Subtype.ext
    change D.lift ^ CyclicNormCarrier.period N D.lift = (D.central : A) ^ (m * (j : ℕ))
    rw [D.period hcomp horder]
    exact D.power
  rw [hsub, map_pow]
  simp only [Units.val_pow_eq_pow_val]
  rw [D.beta_central]
  change ((CanonicalCyclicExtension.primitiveRoot (B * 2 ^ a) ^ (j : ℕ) : cyclotomicClosure) ^
    CyclicNormCarrier.period N D.lift : ℂ) = _
  rw [D.period hcomp horder]
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (CanonicalCyclicExtension.primitiveRoot_mul_power_relation B (2 ^ a) m (j : ℕ))

def line : CyclicNormCarrier.carrier D.subgroup D.lift →* ℂˣ :=
  CyclicNormCarrier.line N D.subgroup D.lift D.proper.le D.lift_centralizes
    (D.power_mem hcomp horder) D.beta
    (Units.map cyclotomicClosure.subtype.toMonoidHom D.value) (D.value_power hcomp horder)

theorem line_subgroup (x : D.subgroup) :
    D.line hcomp horder (Subgroup.inclusion (CyclicNormCarrier.le_carrier D.subgroup D.lift) x) =
      D.beta x :=
  CyclicNormCarrier.line_subgroup N D.subgroup D.lift D.proper.le D.lift_centralizes
    (D.power_mem hcomp horder) D.beta _ (D.value_power hcomp horder) x

theorem line_lift : D.line hcomp horder (CyclicNormCarrier.generator D.subgroup D.lift) =
    Units.map cyclotomicClosure.subtype.toMonoidHom D.value :=
  CyclicNormCarrier.line_generator N D.subgroup D.lift D.proper.le D.lift_centralizes
    (D.power_mem hcomp horder) D.beta _ (D.value_power hcomp horder)

theorem intersection : N ⊓ CyclicNormCarrier.carrier D.subgroup D.lift = D.subgroup := by
  rw [inf_comm]
  exact CyclicNormCarrier.intersection N D.subgroup D.lift D.proper.le D.lift_centralizes
    (D.power_mem hcomp horder)

theorem cover : N ⊔ CyclicNormCarrier.carrier D.subgroup D.lift = ⊤ := by
  apply CyclicNormCarrier.ambient_cover
  rw [D.lift_quotient]
  exact CyclicNormCarrier.split_quotient_generator N φ hcomp

end Candidate
end Feit.CyclicNormMatching
