import Feit.F4CyclicPreimageGeneratorR31
import Feit.F4EqualCyclicPreimageR35
import Feit.TrialityA2OriginalParameterR49
import Feit.TrialityCoprimeOriginalLowerR47
import Feit.TrialityCoprimeOriginalTransportR45
import Feit.G2QuadraticBorelFullOuterR30

/-! Original triality T4, lines331--335: the literal positive lift phi^m
in the three-primary quotient. Its period, order and generation are derived
from the original factorization, reusing the existing pure lift and preimage.
The SAME order-three parameter is fixed by p^m, so exact parameter-line
covariance gives eta invariance on the entire primary complement.
Original Levi preservation and membership of the pure lift in the chosen
theta normalizer remain separate geometric connections; no such conclusion
is smuggled into the cyclic arithmetic. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalPrimaryDataR50
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open G2PlusEvenFixedSubgroupR30 F4CyclicPreimageGeneratorR31
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityCoprimeOriginalLowerR47 TrialityCoprimeOriginalTransportR45

theorem original_cofactor_even (f a m : ℕ) (hf : Even f)
    (hfactor : 3*f=3^a*m) : Even m := by
  apply Nat.not_odd_iff_even.mp
  intro hm
  have ho : Odd (3^a*m) := (by decide : Odd (3 : ℕ)).pow.mul hm
  rw [← hfactor] at ho
  exact (Nat.not_odd_iff_even.mpr hf) (Nat.odd_mul.mp ho).2

theorem original_parameter_primary_fixed
    {T : Type*} [Group T] (t : T) (ht : orderOf t=3)
    (p m : ℕ) (hp : p.Coprime 3) (hm : Even m) : t^(p^m)=t := by
  have hmod : p%3=1 ∨ p%3=2 := by
    have hc : (p%3).Coprime 3 := by
      change Nat.gcd (p%3) 3=1
      rw [← Nat.gcd_rec,Nat.gcd_comm]
      exact hp
    have hlt : p%3<3 := Nat.mod_lt p (by decide)
    interval_cases h : p%3
    · norm_num [h] at hc
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hp2 : (p^2)%3=1 := by
    rw [Nat.pow_mod]
    rcases hmod with h | h <;> norm_num [h]
  obtain ⟨d,hd⟩ := hm
  have hm2 : m=2*d := by omega
  have hpm : (p^m)%3=1 := by
    rw [hm2,pow_mul,Nat.pow_mod,hp2,one_pow]
    decide
  have hpow := pow_mod_orderOf t (p^m)
  rw [ht,hpm,pow_one] at hpow
  exact hpow.symm

variable {S : Type} [Group S] [Finite S] (phi : MulAut S)

theorem original_primary_projection (m : ℕ) :
    preimageMap (normal phi) (outerSubgroup phi m) (outerLift phi m)=
      F4EqualCyclicPreimageR35.cyclicGenerator phi m := by
  apply Subtype.ext
  exact quotientGenerator_image phi m

theorem original_primary_data (f a m : ℕ) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hphi : orderOf phi=3*f) :
    (outerLift phi m)^(3^a)=1 ∧
    orderOf (preimageMap (normal phi) (outerSubgroup phi m) (outerLift phi m))=3^a ∧
    Subgroup.zpowers (preimageMap (normal phi) (outerSubgroup phi m) (outerLift phi m))=⊤ ∧
    Nat.card (outerSubgroup phi m)=3^a ∧ Odd (Nat.card (outerSubgroup phi m)) := by
  have hg : orderOf (generator phi)=3^a*m := (generator_order phi).trans (hphi.trans hfactor)
  have hd : m ∣ orderOf (generator phi) := ⟨3^a,by rw [hg]; ac_rfl⟩
  have ho : orderOf (generator phi^m)=3^a := by
    rw [orderOf_pow_of_dvd hm.ne' hd,hg,Nat.mul_div_cancel _ hm]
  have hcard : Nat.card (outerSubgroup phi m)=3^a :=
    (Nat.card_zpowers _).trans ho
  refine ⟨?_,?_,?_,hcard,?_⟩
  · apply Subtype.ext
    change (outerLift phi m : Ambient phi)^(3^a)=1
    rw [outerLift_val,← pow_mul,Nat.mul_comm m]
    have hp := congrArg Subtype.val (powerElement_eq_one phi)
    change generatorElement phi^orderOf (generator phi)=1 at hp
    rwa [hg] at hp
  · rw [original_primary_projection]
    exact (Subgroup.orderOf_coe _).symm.trans ho
  · rw [original_primary_projection]
    exact top_unique (fun x _ => F4EqualCyclicPreimageR35.cyclicGenerator_spans phi m x)
  · rw [hcard]
    exact (by decide : Odd (3 : ℕ)).pow

theorem original_primary_eta_invariant
    {T : Type} [Group T]
    (H : Subgroup (Ambient phi)) (m : ℕ)
    (huH : (outerLift phi m : Ambient phi)∈H)
    (eta : (normal phi).subgroupOf H →* ℂˣ)
    (parameterLine : T →* ((normal phi).subgroupOf H →* ℂˣ))
    (t : T) (heta : eta=parameterLine t) (ht : orderOf t=3)
    (p : ℕ) (hp : p.Coprime 3) (hm : Even m)
    (hpower : ∀ n, eta (torusOriginal (normal phi) H (outerSubgroup phi m)
      (lowerAction (normal phi) H (outerSubgroup phi m) (outerLift phi m) huH
        ⟨outerLift phi m,Subgroup.mem_zpowers _⟩ n))=
      parameterLine (t^(p^m)) (torusOriginal (normal phi) H (outerSubgroup phi m) n)) :
    ∀ c n, eta (torusOriginal (normal phi) H (outerSubgroup phi m)
      (lowerAction (normal phi) H (outerSubgroup phi m) (outerLift phi m) huH c n))=
      eta (torusOriginal (normal phi) H (outerSubgroup phi m) n) := by
  let u := outerLift phi m
  let g : complement (normal phi) (outerSubgroup phi m) u := ⟨u,Subgroup.mem_zpowers _⟩
  let act := lowerAction (normal phi) H (outerSubgroup phi m) u huH
  let etaT := eta.comp (torusOriginal (normal phi) H (outerSubgroup phi m)).toMonoidHom
  have hfix : act g∈G2QuadraticBorelFullOuterR30.lineStabilizer etaT := by
    intro n
    change eta (torusOriginal (normal phi) H (outerSubgroup phi m) (act g n))=_
    rw [hpower,original_parameter_primary_fixed t ht p m hp hm,← heta]
    rfl
  intro c n
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have hg : g^z=c := Subtype.ext hz
  have hc : act c∈Subgroup.zpowers (act g) :=
    Subgroup.mem_zpowers_iff.mpr ⟨z,by rw [← map_zpow,hg]⟩
  exact (Subgroup.zpowers_le_of_mem (H:=G2QuadraticBorelFullOuterR30.lineStabilizer etaT)
    hfix hc) n

theorem original_factors_complement (f a m : ℕ) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hphi : orderOf phi=3*f) (hcoprime : m.Coprime 3) :
    (outerSubgroup phi (3^a)).IsComplement' (outerSubgroup phi m) := by
  have hg : orderOf (generator phi)=3^a*m := (generator_order phi).trans (hphi.trans hfactor)
  have h3 : 0 < 3^a := pow_pos (by decide) _
  have hd : 3^a ∣ orderOf (generator phi) := ⟨m,hg⟩
  have ho : orderOf (generator phi^(3^a))=m := by
    rw [orderOf_pow_of_dvd h3.ne' hd,hg,Nat.mul_div_cancel_left _ h3]
  have hmcard : Nat.card (outerSubgroup phi (3^a))=m := (Nat.card_zpowers _).trans ho
  have h3card := (original_primary_data phi f a m hm hfactor hphi).2.2.2.1
  apply Subgroup.isComplement'_of_coprime
  · rw [hmcard,h3card,quotient_card,hphi,hfactor]
    exact Nat.mul_comm _ _
  · rw [hmcard,h3card]
    exact hcoprime.pow_right a

#check original_cofactor_even
#check original_parameter_primary_fixed
#check original_primary_projection
#check original_primary_data
#check original_primary_eta_invariant
#check original_factors_complement
end Feit.TrialityA2OriginalPrimaryDataR50
