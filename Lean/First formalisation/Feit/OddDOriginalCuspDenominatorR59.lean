import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Order

/-! Elementary arithmetic of the SAME original classical degree polynomials.
GM 4.4.15 and 2.3.25 give the raw formal identity at the established cuspidal
symbol X=(0,...,2*s-1), Y=empty. The actual split cusp has s even; the twisted
cusp has s odd>=3. e_s below is the literal published exponent. O_cusp is the
single classical orthogonal factor's q-prime order, with no extra central torus.
The substitution q->q^f occurs once: f=2 for the single rational y=1 cusp,
and f=1 for each of the two separate y=0 cusps.

The original order/hook factor lists and GM 2.5.11 complete-data polynomial
Jordan equality must denote the actual labels/root data. They are NOT inferred
from a numerical degree equality at one q. No normalized trailing coefficient,
special denominator, component order, Taylor total or projector dimension is
an input. This finite polynomial calculation does not reconstruct symbol
classification, Jordan decomposition or character theory. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
open Polynomial
namespace Feit.OddDOriginalCuspDenominatorR59

def unitProduct (factors : List (ℕ × ℚ)) : ℚ[X] :=
  (factors.map fun a => X^a.1 - C a.2).prod

def ValidFactors (factors : List (ℕ × ℚ)) : Prop :=
  ∀ a ∈ factors, 0 < a.1 ∧ (a.2 = 1 ∨ a.2 = -1)

def cuspExponent (s : ℕ) : ℕ := ∑ k ∈ Finset.range s, Nat.choose (2*k) 2

def cuspDen (s f : ℕ) : ℚ[X] :=
  ∏ j : Fin (2*s), ∏ k ∈ Finset.Icc 1 j.val, (X^(2*f*k)-1)

def cuspVand (s f : ℕ) : ℚ[X] :=
  ∏ j : Fin (2*s), ∏ i ∈ Finset.range j.val, (X^(f*j.val)-X^(f*i))

/-- Raw classical cusp/order polynomial input at the actual symbol and q^f.
Only order factors and the uniform degree formula are supplied. -/
structure OriginalCuspInput (s f : ℕ) (D O : ℚ[X])
    (orderFactors : List (ℕ × ℚ)) : Prop where
  order_valid : ValidFactors orderFactors
  order_formula : O = unitProduct orderFactors
  raw_degree : C ((2:ℚ)^((2*s-1)/2)) * X^(f*cuspExponent s) * cuspDen s f * D =
    O * cuspVand s f

/-- Actual split/unitary hook factors after extraction of their standard q-power. -/
structure OriginalHookInput (D : ℚ[X]) (a : ℕ)
    (numerator denominator : List (ℕ × ℚ)) : Prop where
  numerator_valid : ValidFactors numerator
  denominator_valid : ValidFactors denominator
  raw_hook : X^a * unitProduct numerator = D * unitProduct denominator

private theorem tc_one : (1 : ℚ[X]).trailingCoeff = 1 := by
  simp [Polynomial.trailingCoeff]

private theorem tc_C (a : ℚ) : (C a).trailingCoeff = a := by
  simp [Polynomial.trailingCoeff]

private theorem tc_X_pow (n : ℕ) : (X^n : ℚ[X]).trailingCoeff = 1 := by
  simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_X_pow]

private theorem unit_mul {P Q : ℚ[X]}
    (hP : P.trailingCoeff^2=1) (hQ : Q.trailingCoeff^2=1) :
    (P*Q).trailingCoeff^2=1 := by
  rw [trailingCoeff_mul, mul_pow, hP, hQ, one_mul]

private theorem unit_prod {I : Type*} (S : Finset I) (P : I → ℚ[X])
    (hP : ∀ i ∈ S, (P i).trailingCoeff^2=1) :
    (∏ i ∈ S, P i).trailingCoeff^2=1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tc_one]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact unit_mul (hP i (by simp)) (ih (fun j hj => hP j (by simp [hj])))

private theorem unit_factor {d : ℕ} {e : ℚ} (hd : 0 < d) (he : e=1 ∨ e=-1) :
    (X^d-C e : ℚ[X]).trailingCoeff^2=1 := by
  have hc : (X^d-C e : ℚ[X]).coeff 0 = -e := by
    simp [Polynomial.coeff_X_pow, Nat.ne_of_lt hd]
  have hn : (X^d-C e : ℚ[X]).coeff 0 ≠ 0 := by
    rw [hc]
    rcases he with rfl | rfl <;> norm_num
  rw [trailingCoeff_eq_coeff_zero hn, hc]
  rcases he with rfl | rfl <;> norm_num

private theorem unit_product (fs : List (ℕ × ℚ)) (h : ValidFactors fs) :
    (unitProduct fs).trailingCoeff^2=1 := by
  induction fs with
  | nil => simp [unitProduct, tc_one]
  | cons a fs ih =>
    have ha := h a (by simp)
    have ht : ValidFactors fs := fun b hb => h b (by simp [hb])
    simpa only [unitProduct, List.map_cons, List.prod_cons] using
      unit_mul (unit_factor ha.1 ha.2) (ih ht)

private theorem unit_cuspDen (s f : ℕ) (hf : 0 < f) :
    (cuspDen s f).trailingCoeff^2=1 := by
  apply unit_prod
  intro j _
  apply unit_prod
  intro k hk
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  simpa only [C_1] using unit_factor (d:=2*f*k) (e:=1)
    (Nat.mul_pos (Nat.mul_pos (by decide) hf) hk0) (Or.inl rfl)

private theorem unit_difference (f i j : ℕ) (hf : 0 < f) (hij : i < j) :
    (X^(f*j)-X^(f*i) : ℚ[X]).trailingCoeff^2=1 := by
  have he : f*j = f*i+f*(j-i) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hij.le]
  have hp : (X^(f*j)-X^(f*i) : ℚ[X]) = X^(f*i)*(X^(f*(j-i))-1) := by
    rw [he, pow_add]
    ring
  rw [hp]
  apply unit_mul (by simp [tc_X_pow])
  simpa only [C_1] using unit_factor (d:=f*(j-i)) (e:=1)
    (Nat.mul_pos hf (Nat.sub_pos_of_lt hij)) (Or.inl rfl)

private theorem unit_cuspVand (s f : ℕ) (hf : 0 < f) :
    (cuspVand s f).trailingCoeff^2=1 := by
  apply unit_prod
  intro j _
  apply unit_prod
  intro i hi
  exact unit_difference f i j.val hf (Finset.mem_range.mp hi)

/-- The raw formula yields the cusp's signed dyadic trailing coefficient. -/
theorem cusp_scaled_trailing {s f : ℕ} (hs : 0 < s) (hf : 0 < f)
    {D O : ℚ[X]} {fs : List (ℕ × ℚ)} (h : OriginalCuspInput s f D O fs) :
    ((2:ℚ)^(s-1)*D.trailingCoeff)^2=1 := by
  have hb : (2*s-1)/2 = s-1 := by omega
  have ho : O.trailingCoeff^2=1 := by rw [h.order_formula]; exact unit_product fs h.order_valid
  have hd := unit_cuspDen s f hf
  have hv := unit_cuspVand s f hf
  have he := congrArg Polynomial.trailingCoeff h.raw_degree
  simp only [trailingCoeff_mul, tc_C, tc_X_pow, mul_one, hb] at he
  have he2 := congrArg (fun x : ℚ => x^2) he
  change ((2:ℚ)^(s-1) * (cuspDen s f).trailingCoeff * D.trailingCoeff)^2 =
    (O.trailingCoeff * (cuspVand s f).trailingCoeff)^2 at he2
  simp only [mul_pow, hd, ho, hv, mul_one, one_mul] at he2
  simpa only [mul_pow] using he2

private theorem dyadic_den {q : ℚ} {b : ℕ} (h : ((2:ℚ)^b*q)^2=1) : q.den=2^b := by
  have hn : (2:ℚ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have hi : (((2:ℚ)^b)⁻¹).den=2^b := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Rat.inv_natCast_den_of_pos (a := 2^b) (pow_pos (by decide) b))
  rcases sq_eq_one_iff.mp h with he | he
  · have hq : q=((2:ℚ)^b)⁻¹ := by
      apply (mul_left_cancel₀ hn)
      rw [he, mul_inv_cancel₀ hn]
    rw [hq]
    exact hi
  · have hq : q= -((2:ℚ)^b)⁻¹ := by
      apply (mul_left_cancel₀ hn)
      rw [he, mul_neg, mul_inv_cancel₀ hn]
    rw [hq, Rat.den_neg_eq_den]
    exact hi

/-- q->q^f changes exponents; it does not create a second cusp factor. -/
theorem cusp_denominator {s f : ℕ} (hs : 0 < s) (hf : 0 < f)
    {D O : ℚ[X]} {fs : List (ℕ × ℚ)} (h : OriginalCuspInput s f D O fs) :
    D.trailingCoeff.den=2^(s-1) :=
  dyadic_den (cusp_scaled_trailing hs hf h)

private theorem hook_unit {D : ℚ[X]} {a : ℕ} {num den : List (ℕ × ℚ)}
    (h : OriginalHookInput D a num den) : D.trailingCoeff^2=1 := by
  have hn := unit_product num h.numerator_valid
  have hd := unit_product den h.denominator_valid
  have he := congrArg Polynomial.trailingCoeff h.raw_hook
  simp only [trailingCoeff_mul, tc_X_pow, one_mul] at he
  have hh := congrArg (fun x : ℚ => x^2) he
  simpa only [mul_pow, hn, hd, mul_one] using hh.symm

/-- Formal GM 2.5.11 with one actual q^2 cusp, at the paired complete-data labels. -/
theorem y1_jordan_denominator {s : ℕ} (hs : 0 < s)
    {Drho Dcusp DA OG OH Ocusp : ℚ[X]}
    {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hc : OriginalCuspInput s 2 Dcusp Ocusp c)
    (ha : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG=unitProduct g) (hOH : OH=unitProduct h)
    (hJordan : Drho*OH=OG*Dcusp*DA) : Drho.trailingCoeff.den=2^(s-1) := by
  have hg' : OG.trailingCoeff^2=1 := by rw [hOG]; exact unit_product g hg
  have hh' : OH.trailingCoeff^2=1 := by rw [hOH]; exact unit_product h hh
  have ha' := hook_unit ha
  have he := congrArg Polynomial.trailingCoeff hJordan
  simp only [trailingCoeff_mul] at he
  have hsq : Drho.trailingCoeff^2=Dcusp.trailingCoeff^2 := by
    have he2 := congrArg (fun x : ℚ => x^2) he
    change (Drho.trailingCoeff * OH.trailingCoeff)^2 =
      (OG.trailingCoeff * Dcusp.trailingCoeff * DA.trailingCoeff)^2 at he2
    simpa only [mul_pow, hg', hh', ha', mul_one, one_mul] using he2
  apply dyadic_den
  simpa only [mul_pow, hsq] using cusp_scaled_trailing hs (by decide : 0<2) hc

/-- The separate y=0 branch has two rational q-cusp factors, hence two denominators.
This is shared arithmetic only; no y=0 packet/line/field conclusion is asserted. -/
theorem y0_jordan_denominator {s : ℕ} (hs : 0 < s)
    {Drho D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hc1 : OriginalCuspInput s 1 D1 O1 c1) (hc2 : OriginalCuspInput s 1 D2 O2 c2)
    (ha : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG=unitProduct g) (hOH : OH=unitProduct h)
    (hJordan : Drho*OH=OG*D1*D2*DA) : Drho.trailingCoeff.den=2^(2*(s-1)) := by
  have hg' : OG.trailingCoeff^2=1 := by rw [hOG]; exact unit_product g hg
  have hh' : OH.trailingCoeff^2=1 := by rw [hOH]; exact unit_product h hh
  have ha' := hook_unit ha
  have he := congrArg Polynomial.trailingCoeff hJordan
  simp only [trailingCoeff_mul] at he
  have hsq : Drho.trailingCoeff^2=D1.trailingCoeff^2*D2.trailingCoeff^2 := by
    have he2 := congrArg (fun x : ℚ => x^2) he
    change (Drho.trailingCoeff * OH.trailingCoeff)^2 =
      (OG.trailingCoeff * D1.trailingCoeff * D2.trailingCoeff * DA.trailingCoeff)^2 at he2
    simpa only [mul_pow, hg', hh', ha', mul_one, one_mul] using he2
  have h1 := cusp_scaled_trailing hs (by decide : 0<1) hc1
  have h2 := cusp_scaled_trailing hs (by decide : 0<1) hc2
  apply dyadic_den
  rw [show 2*(s-1)=(s-1)+(s-1) by omega, pow_add, mul_pow, mul_pow, hsq]
  calc
    ((2:ℚ)^(s-1))^2*((2:ℚ)^(s-1))^2*(D1.trailingCoeff^2*D2.trailingCoeff^2) =
        ((2:ℚ)^(s-1)*D1.trailingCoeff)^2*((2:ℚ)^(s-1)*D2.trailingCoeff)^2 := by ring
    _ = 1 := by rw [h1,h2,one_mul]

end Feit.OddDOriginalCuspDenominatorR59
