import Feit.SourceFiniteFieldConventionR5
import Mathlib.Tactic.Ring

/-! Exact cycle lattice evaluation with the original signed denominator.
A COMMON root order h need not divide every cycle order Q^d-1. The actual
relation h*S=(Q^d-1)*B suffices. Telescoping the cycle relation produces S;
the fixed SAME-psi rank-one pairing then has precisely this exponent.
No ambient toral-duality or source-series equality is supplied. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceCycleLatticePairingR7

theorem roots_of_relation (m h S B : ℤ) (hm : m≠0) (hh : h≠0)
    (hr : h*S=m*B) :
    SignedComplexRootsR4.root m^S=SignedComplexRootsR4.root h^B := by
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val,SignedComplexRootsR4.root,Units.val_mk0]
  rw [←Complex.exp_int_mul,←Complex.exp_int_mul]
  congr 1
  have hm' : (m:ℂ)≠0 := Int.cast_ne_zero.mpr hm
  have hh' : (h:ℂ)≠0 := Int.cast_ne_zero.mpr hh
  have hc : (h:ℂ)*(S:ℂ)=(m:ℂ)*(B:ℂ) := by exact_mod_cast hr
  have he : (S:ℂ)/(m:ℂ)=(B:ℂ)/(h:ℂ) := by
    apply (div_eq_div_iff hm' hh').mpr
    calc
      (S:ℂ)*(h:ℂ)=(h:ℂ)*(S:ℂ) := mul_comm _ _
      _ = (m:ℂ)*(B:ℂ) := hc
      _ = (B:ℂ)*(m:ℂ) := mul_comm _ _
  calc
    (S:ℂ)*(2*Real.pi*Complex.I/(m:ℂ))=
      (2*Real.pi*Complex.I)*((S:ℂ)/(m:ℂ)) := by ring
    _ = (2*Real.pi*Complex.I)*((B:ℂ)/(h:ℂ)) := by rw [he]
    _ = _ := by ring

theorem weighted_difference_sum (Q : ℤ) (a : ℕ → ℤ) (d : ℕ) :
    (∑ j∈Finset.range d,Q^j*(Q*a (j+1)-a j))=Q^d*a d-a 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

theorem cycle_lattice_relation (Q h : ℤ) (a b : ℕ → ℤ) (d : ℕ)
    (ha : a d=a 0) (hr : ∀ j<d,Q*a (j+1)-a j=h*b j) :
    h*(∑ j∈Finset.range d,Q^j*b j)=(Q^d-1)*a 0 := by
  calc
    h*(∑ j∈Finset.range d,Q^j*b j)=∑ j∈Finset.range d,Q^j*(h*b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j∈Finset.range d,Q^j*(Q*a (j+1)-a j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hr j (Finset.mem_range.mp hj)]
    _ = Q^d*a d-a 0 := weighted_difference_sum Q a d
    _ = _ := by rw [ha]; ring

theorem cycle_product (T : Type*) [CommGroup T] (Q : ℤ) (b : ℕ → ℤ)
    (x : T) (d : ℕ) :
    (∏ j∈Finset.range d,(x^(Q^j))^(b j))=x^(∑ j∈Finset.range d,Q^j*b j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ,ih,zpow_add,zpow_mul]

open FiniteTorusCharacterFourierR3 SourceScalarTorusConventionR4

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : PrimeToRootConventionR4.Convention L p)
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀ x,phi x=x^Q) (hQ : (Q:L)=0)

def powerCharacter (d : ℕ) (hd : 0<d) (S : ℤ) : fixedTorus phi d →* ℂˣ where
  toFun x := character L p psi phi Q hphi hQ d hd (x^S)
  map_one' := by simp
  map_mul' x y := by simp only [mul_zpow,map_mul]

theorem pairing_eq_power (d : ℕ) (hd : 0<d) (h : ℕ) (hh : 0<h) (B S : ℤ)
    (s : fixedTorus phi d)
    (hs : character L p psi phi Q hphi hQ d hd s=SignedComplexRootsR4.root (h:ℤ)^B)
    (hr : (h:ℤ)*S=(Q^d-1)*B) :
    SourceScalarTorusPairingR4.pairing L p psi phi Q hphi hQ d hd s=
      powerCharacter L p psi phi Q hphi hQ d hd S := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (generator_generates L p psi phi Q hphi hQ d hd) _ _).mpr
  rw [SourceScalarTorusPairingR4.pairing_generator,hs]
  change SignedComplexRootsR4.root (h:ℤ)^B=
    character L p psi phi Q hphi hQ d hd ((generator L p psi phi Q hphi hQ d hd)^S)
  rw [map_zpow,character_generator]
  exact (roots_of_relation (Q^d-1) h S B (denominator_ne_zero L Q hQ d hd)
    (by exact_mod_cast hh.ne') hr).symm

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

theorem pairing_eq_psi_power (psi : SourceFiniteFieldConventionR5.Convention L p)
    (d : ℕ) (hd : 0<d) (h : ℕ) (hh : 0<h) (B S : ℤ)
    (s : fixedTorus phi d) (hs : (psi s.val).val=SignedComplexRootsR4.root (h:ℤ)^B)
    (hr : (h:ℤ)*S=(Q^d-1)*B) (x : fixedTorus phi d) :
    SourceScalarTorusPairingR4.pairing L p (SourceFiniteFieldConventionR5.torsionConvention F L p psi)
      phi Q hphi hQ d hd s x=(psi (x.val^S)).val := by
  rw [pairing_eq_power L p (SourceFiniteFieldConventionR5.torsionConvention F L p psi)
    phi Q hphi hQ d hd h hh B S s hs hr]
  rfl

theorem pairing_eq_cycle_product (psi : SourceFiniteFieldConventionR5.Convention L p)
    (d : ℕ) (hd : 0<d) (h : ℕ) (hh : 0<h) (a b : ℕ → ℤ)
    (ha : a d=a 0) (hr : ∀ j<d,Q*a (j+1)-a j=(h:ℤ)*b j)
    (s : fixedTorus phi d) (hs : (psi s.val).val=SignedComplexRootsR4.root (h:ℤ)^(a 0))
    (x : fixedTorus phi d) :
    SourceScalarTorusPairingR4.pairing L p (SourceFiniteFieldConventionR5.torsionConvention F L p psi)
      phi Q hphi hQ d hd s x=(psi (∏ j∈Finset.range d,(x.val^(Q^j))^(b j))).val := by
  rw [cycle_product]
  exact pairing_eq_psi_power L p phi Q hphi hQ F psi d hd h hh (a 0)
    (∑ j∈Finset.range d,Q^j*b j) s hs (cycle_lattice_relation Q h a b d ha hr) x

end Feit.SourceCycleLatticePairingR7
