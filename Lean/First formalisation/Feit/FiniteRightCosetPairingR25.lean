import Feit.FiniteRepresentationHermitianFormR25

/-! Literal right-coset pairing and its exact ambient-sum normalization.
Coinduction uses f(p*x)=rho(p)f(x), so the quotient here is by P*x. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteRightCosetPairingR25
open FiniteFunctionHermitianAverageR25 FiniteRepresentationHermitianFormR25

variable {G : Type*} [Group G] [Fintype G] (P : Subgroup G)

local instance subgroupFintype : Fintype P := Fintype.ofFinite _
local instance rightFintype : Fintype (Quotient (QuotientGroup.rightRel P)) :=
  Fintype.ofFinite _

def rightFactor : G ≃ (Quotient (QuotientGroup.rightRel P)) × P where
  toFun x := ⟨Quotient.mk _ x, ⟨x * (Quotient.out (Quotient.mk _ x))⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out x)⟩⟩
  invFun qp := (qp.2 : G) * qp.1.out
  left_inv x := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  right_inv := by
    rintro ⟨q, p⟩
    have hq : Quotient.mk (QuotientGroup.rightRel P) ((p : G) * q.out) = q := by
      calc
        _ = Quotient.mk _ q.out := by
          apply Quotient.sound
          apply QuotientGroup.rightRel_apply.mpr
          simpa only [mul_inv_rev, mul_inv_cancel_left] using P.inv_mem p.property
        _ = q := Quotient.out_eq q
    refine Prod.ext hq ?_
    apply Subtype.ext
    change ((p : G) * q.out) * (Quotient.out
      (Quotient.mk (QuotientGroup.rightRel P) ((p : G) * q.out)))⁻¹ = p
    rw [hq]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

def rightValue (b : G → ℂ) (hb : ∀ p : P, ∀ x, b ((p : G) * x) = b x) :
    Quotient (QuotientGroup.rightRel P) → ℂ :=
  Quotient.lift b fun x y hxy => by
    have h := hb ⟨y * x⁻¹, QuotientGroup.rightRel_apply.mp hxy⟩ x
    change b ((y * x⁻¹) * x) = b x at h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h.symm

theorem rightValue_mk (b : G → ℂ) (hb : ∀ p : P, ∀ x, b ((p : G) * x) = b x)
    (x : G) : rightValue P b hb (Quotient.mk _ x) = b x := rfl

theorem rightValue_out (b : G → ℂ) (hb : ∀ p : P, ∀ x, b ((p : G) * x) = b x)
    (q : Quotient (QuotientGroup.rightRel P)) : rightValue P b hb q = b q.out := by
  exact (congrArg (rightValue P b hb) (Quotient.out_eq q)).symm

def cosetSum (b : G → ℂ) (hb : ∀ p : P, ∀ x, b ((p : G) * x) = b x) : ℂ :=
  ∑ q : Quotient (QuotientGroup.rightRel P), rightValue P b hb q

theorem sum_eq_card_mul_cosetSum (b : G → ℂ)
    (hb : ∀ p : P, ∀ x, b ((p : G) * x) = b x) :
    (∑ x : G, b x) = (Nat.card P : ℂ) * cosetSum P b hb := by
  calc
    _ = ∑ qp : (Quotient (QuotientGroup.rightRel P)) × P, b ((qp.2 : G) * qp.1.out) :=
      (Fintype.sum_equiv (rightFactor P).symm _ b (fun _ => rfl)).symm
    _ = ∑ q : Quotient (QuotientGroup.rightRel P), ∑ p : P, b ((p : G) * q.out) :=
      Fintype.sum_prod_type _
    _ = ∑ q : Quotient (QuotientGroup.rightRel P), ∑ _p : P, b q.out := by
      apply Finset.sum_congr rfl
      intro q _
      exact Finset.sum_congr rfl (fun p _ => hb p q.out)
    _ = (Nat.card P : ℂ) * cosetSum P b hb := by
      simp only [cosetSum, rightValue_out, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card, Finset.mul_sum]

theorem cosetSum_eq_inv_mul_sum (b : G → ℂ)
    (hb : ∀ p : P, ∀ x, b ((p : G) * x) = b x) :
    cosetSum P b hb = (Nat.card P : ℂ)⁻¹ * ∑ x : G, b x := by
  have hc : (Nat.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [sum_eq_card_mul_cosetSum P b hb, inv_mul_cancel_left₀ hc]

variable {L : Type*} [Group L] [Fintype L] {d : ℕ}
  (rho : Representation ℂ L (Fin d → ℂ)) (j : P →* L)

theorem coind_value_invariant
    (f g : Representation.coindV P.subtype (rho.comp j)) (p : P) (x : G) :
    form rho (f.val ((p : G) * x)) (g.val ((p : G) * x)) = form rho (f.val x) (g.val x) := by
  change form rho (f.val (P.subtype p * x)) (g.val (P.subtype p * x)) = _
  rw [f.property p x, g.property p x]
  exact form_comp_invariant rho j p (f.val x) (g.val x)

def inducedPair (f g : Representation.coindV P.subtype (rho.comp j)) : ℂ :=
  cosetSum P (fun x => form rho (f.val x) (g.val x)) (coind_value_invariant P rho j f g)

theorem finitePair_eq_card_mul_inducedPair
    (f g : Representation.coindV P.subtype (rho.comp j)) :
    finitePair (fun l => rho l) f.val g.val = (Nat.card P : ℂ) * inducedPair P rho j f g :=
  sum_eq_card_mul_cosetSum P _ (coind_value_invariant P rho j f g)

theorem inducedPair_eq_inv_mul_finitePair
    (f g : Representation.coindV P.subtype (rho.comp j)) :
    inducedPair P rho j f g = (Nat.card P : ℂ)⁻¹ * finitePair (fun l => rho l) f.val g.val :=
  cosetSum_eq_inv_mul_sum P _ (coind_value_invariant P rho j f g)

end Feit.FiniteRightCosetPairingR25
