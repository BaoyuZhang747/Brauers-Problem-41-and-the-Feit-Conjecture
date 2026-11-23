import Feit.FiniteFieldPowerIndexR3
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Two maps out of a finite field agreeing on a multiplicative subgroup
larger than any proper subfield agree everywhere. In a quadratic finite
field extension this applies to the actual norm-one group. The conclusion
is derived from the equalizer subfield and its exact vector-space cardinality;
no generation or automorphism-faithfulness input is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.FiniteFieldLargeSubgroupRigidityR7

variable (K E : Type*) [Field K] [Finite K] [Field E]

theorem eq_of_large_subgroup (G : Subgroup Kˣ)
    (hlarge : Nat.card K < (Nat.card G+1)^2)
    (f g : K →+* E) (hfg : ∀z : G,f (z.val : K)=g (z.val : K)) : f=g := by
  let S : Subfield K := f.eqLocusField g
  let emb : G → Sˣ := fun z => Units.mk0 ⟨(z.val:K),hfg z⟩ (by
    intro he
    exact z.val.ne_zero (congrArg (fun s : S => s.val) he))
  have hemb : Function.Injective emb := by
    intro a b he
    apply Subtype.ext
    apply Units.ext
    exact congrArg (fun u : Sˣ => (u.val : K)) he
  have hcard : Nat.card G+1≤Nat.card S := by
    have hc := Nat.card_le_card_of_injective emb hemb
    rw [Nat.card_units] at hc
    have hp : 0<Nat.card S := Nat.card_pos
    omega
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype S := Fintype.ofFinite S
  have hpow : Nat.card K=Nat.card S^Module.finrank S K := Module.natCard_eq_pow_finrank
  have hdim : Module.finrank S K=1 := by
    have hp : 0<Module.finrank S K := Module.finrank_pos
    by_contra hn
    have htwo : 2≤Module.finrank S K := by omega
    have hle : (Nat.card G+1)^2≤Nat.card K := by
      calc
        (Nat.card G+1)^2≤Nat.card S^2 := Nat.pow_le_pow_left hcard 2
        _≤Nat.card S^Module.finrank S K := Nat.pow_le_pow_right Nat.card_pos htwo
        _=Nat.card K := hpow.symm
    omega
  apply RingHom.ext
  intro x
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (1:K) one_ne_zero).mp hdim x
  have hcx : (c:K)=x := by
    change (c.val:K)*1=x at hc
    simpa only [mul_one] using hc
  rw [←hcx]
  exact c.property

variable (F : Type*) [Field F] [Finite F] [Algebra F K]
  (hquad : Module.finrank F K=2)

theorem eq_of_normOne (f g : K →+* E)
    (hfg : ∀z : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad,
      f (z.val : K)=g (z.val : K)) : f=g := by
  apply eq_of_large_subgroup K E (CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad) _ f g hfg
  rw [FiniteFieldPowerIndexR3.normOneUnits_card,QuadraticFiniteFieldTraceOneR2.card_eq F K hquad]
  exact Nat.pow_lt_pow_left (by omega) (by decide : 2≠0)

theorem eq_of_normOne_generator
    (z : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad)
    (hz : ∀x : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad,
      x∈Subgroup.zpowers z) (f g : K →+* E)
    (hfg : f (z.val : K)=g (z.val : K)) : f=g := by
  apply eq_of_normOne K E F hquad f g
  intro x
  obtain ⟨i,rfl⟩ := hz x
  simpa only [Subgroup.coe_zpow,Units.val_zpow_eq_zpow_val,map_zpow₀,hfg]

end Feit.FiniteFieldLargeSubgroupRigidityR7
