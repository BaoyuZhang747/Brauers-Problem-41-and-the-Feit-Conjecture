import Feit.StandardUnitaryCyclicOuterR7
import Feit.UnitaryNoGraphOrderR6

/-! No-graph arithmetic for the ACTUAL image of the SU character stabilizer.
The prime Frobenius and quadratic graph are literal coefficient maps on K.
Their outer orders are proved from q=p^f and the actual quotient equivalence.
The root exponent k and odd order r satisfy k*r=f, and graph times Frobenius^k
generates E with an actual GU compensation fixing the original character. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryNoGraphArithmeticR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 StandardUnitaryOuterFactorsR7
open SourceUnitaryActionOuterR7 StandardUnitaryStabilizerImageR7
open StandardUnitaryCyclicOuterR7 CyclicSubgroupCanonicalGeneratorR6
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def primeWord : MulAut (standardSU F K hquad n) := by
  let : Finite K := finite_extension F K hquad
  exact coefficientAutomorphism F K hquad n
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K).toRingEquiv

theorem coefficients_pow (tau : K ≃ₐ[ZMod p] K) (k : ℕ) :
    (coefficientAutomorphism F K hquad n tau.toRingEquiv)^k=
      coefficientAutomorphism F K hquad n (tau^k).toRingEquiv := by
  induction k with
  | zero =>
    change 1=coefficientAutomorphism F K hquad n (RingEquiv.refl K)
    exact (coefficients_refl F K hquad n).symm
  | succ k ih =>
    rw [pow_succ,ih,coefficients_comp]
    rfl

theorem primeWord_pow (k : ℕ) :
    (primeWord F K hquad n p)^k=coefficientAutomorphism F K hquad n
      (by
        let : Finite K := finite_extension F K hquad
        exact ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^k).toRingEquiv) := by
  let : Finite K := finite_extension F K hquad
  exact coefficients_pow F K hquad n p
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K) k

theorem projection_primeWord : projection F K hquad n (primeWord F K hquad n p)=
    frobeniusClass F K hquad n p := rfl

include hquad in
theorem prime_degree (f : ℕ) (hq : Nat.card F=p^f) : Module.finrank (ZMod p) K=2*f := by
  let : Finite K := finite_extension F K hquad
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  calc
    p^Module.finrank (ZMod p) K=Nat.card K := by
      simpa only [Nat.card_zmod] using (Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=K)).symm
    _=Nat.card F^2 := card_eq F K hquad
    _=p^(2*f) := by rw [hq,←pow_mul]; congr 1; omega

theorem graph_eq_frobenius_power (f : ℕ) (hq : Nat.card F=p^f) :
    projection F K hquad n (graph F K hquad n)=frobeniusClass F K hquad n p^f := by
  let : Finite K := finite_extension F K hquad
  have he : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f).toRingEquiv=
      (sigma F K hquad).toRingEquiv := by
    apply RingEquiv.ext
    intro x
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f) x=sigma F K hquad x
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,
      sigma_apply,hq]
  calc
    projection F K hquad n (graph F K hquad n)=coefficientHom F K hquad n p
        ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f) := by
      change projection F K hquad n (coefficientAutomorphism F K hquad n (sigma F K hquad).toRingEquiv)=
        projection F K hquad n (coefficientAutomorphism F K hquad n _)
      rw [he]
    _=frobeniusClass F K hquad n p^f := map_pow _ _ _

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem outer_card_two_mul (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f) :
    Nat.card (Outer F K hquad n)=2*f :=
  (outer_card F K hquad n p hKL hn).trans (prime_degree F K hquad p f hq)

include hKL in
theorem graph_order (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f) :
    orderOf (projection F K hquad n (graph F K hquad n))=2 := by
  let : Finite K := finite_extension F K hquad
  let : Finite (Outer F K hquad n) := Finite.of_surjective
    (coefficientHom F K hquad n p) (coefficientHom_surjective F K hquad n p hKL hn)
  have hf : 0<f := by
    have hc : 1<Nat.card F := Finite.one_lt_card
    by_contra h
    have : f=0 := by omega
    rw [this,pow_zero] at hq
    omega
  rw [graph_eq_frobenius_power F K hquad n p f hq,orderOf_pow,
    frobeniusClass_order F K hquad n p hKL hn,prime_degree F K hquad p f hq,
    Nat.gcd_eq_right (dvd_mul_left f 2)]
  simpa only [Nat.mul_comm] using Nat.mul_div_cancel_left 2 hf

include hKL in
theorem noGraph_arithmetic (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (standardSU F K hquad n))
    (hno : projection F K hquad n (graph F K hquad n)∉image F K hquad n chi) :
    let r := Nat.card (image F K hquad n chi)
    let k := f/r
    Odd r ∧ r∣f ∧ 0<k ∧ k*r=f ∧
    image F K hquad n chi=Subgroup.zpowers
      (projection F K hquad n (graph F K hquad n)*frobeniusClass F K hquad n p^k) ∧
    ∃g : standardGU F K hquad n,
      Irr.automorphism (conjugation F K hquad n g*
        (graph F K hquad n*(primeWord F K hquad n p)^k)) chi=chi := by
  let : Finite K := finite_extension F K hquad
  letI := outer_cyclic F K hquad n p hKL hn
  letI : CommGroup (Outer F K hquad n) := IsCyclic.commGroup
  letI : Finite (Outer F K hquad n) := Finite.of_surjective
    (coefficientHom F K hquad n p) (coefficientHom_surjective F K hquad n p hKL hn)
  let E := image F K hquad n chi
  let phi := frobeniusClass F K hquad n p
  let gamma := projection F K hquad n (graph F K hquad n)
  have hc : Nat.card (Outer F K hquad n)=2*f := outer_card_two_mul F K hquad n p hKL hn f hq
  have hf : 0<f := by have := Nat.card_pos (α:=Outer F K hquad n); omega
  have hg : orderOf gamma=2 := graph_order F K hquad n p hKL hn f hq
  have hr : Odd (Nat.card E) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hp : gamma^(Nat.card E)=1 := orderOf_dvd_iff_pow_eq_one.mp (hg ▸ he.two_dvd)
    have hm : gamma∈(powMonoidHom (Nat.card E) : Outer F K hquad n →* Outer F K hquad n).ker := hp
    apply hno
    exact (congrArg (fun H : Subgroup (Outer F K hquad n) => gamma∈H)
      (subgroup_eq_power_kernel (Outer F K hquad n) E)).mpr hm
  have hd : Nat.card E∣f := by
    have hdiv := Subgroup.card_subgroup_dvd_card E
    rw [hc] at hdiv
    exact hr.coprime_two_right.dvd_of_dvd_mul_left hdiv
  have hk : 0<f/Nat.card E := Nat.div_pos (Nat.le_of_dvd hf hd) Nat.card_pos
  have hkr : (f/Nat.card E)*Nat.card E=f := Nat.div_mul_cancel hd
  have hphi : orderOf phi=Nat.card (Outer F K hquad n) :=
    (frobeniusClass_order F K hquad n p hKL hn).trans (outer_card F K hquad n p hKL hn).symm
  have hm := canonical_generator_mem (Outer F K hquad n) phi hphi E
  have ho := canonical_generator_order (Outer F K hquad n) phi hphi E
  rw [hc,Nat.mul_div_assoc 2 hd] at hm ho
  have hh : 2*((Nat.card E+1)/2)=Nat.card E+1 := by obtain ⟨s,hs⟩ := hr; omega
  have hword : gamma*phi^(f/Nat.card E)=
      (phi^(2*(f/Nat.card E)))^((Nat.card E+1)/2) := by
    change projection F K hquad n (graph F K hquad n)*phi^(f/Nat.card E)=_
    rw [graph_eq_frobenius_power F K hquad n p f hq,←pow_add,←pow_mul]
    congr 1
    calc
      f+f/Nat.card E=(f/Nat.card E)*(Nat.card E+1) := by rw [Nat.mul_add,Nat.mul_one,hkr]
      _=(2*(f/Nat.card E))*((Nat.card E+1)/2) := by nlinarith [congrArg (fun t : ℕ => (f/Nat.card E)*t) hh]
  have hwmem : gamma*phi^(f/Nat.card E)∈E := by rw [hword]; exact E.pow_mem hm _
  have hworder : orderOf (gamma*phi^(f/Nat.card E))=Nat.card E := by
    rw [hword]
    have hcop : Nat.Coprime (orderOf (phi^(2*(f/Nat.card E)))) ((Nat.card E+1)/2) := by
      rw [ho]
      exact (UnitaryNoGraphOrderR6.half_successor_coprime _ hr).symm
    rw [hcop.orderOf_pow,ho]
  have hgen : E=Subgroup.zpowers (gamma*phi^(f/Nat.card E)) := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hwmem)
    rw [Nat.card_zpowers,hworder]
  refine ⟨hr,hd,hk,hkr,hgen,?_⟩
  apply (image_mem_iff_compensated F K hquad n hKL hn chi _).mp
  simpa only [map_mul,map_pow,projection_primeWord] using hwmem

end Feit.StandardUnitaryNoGraphArithmeticR7
