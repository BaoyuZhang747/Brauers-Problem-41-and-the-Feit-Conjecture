import Feit.CyclicLiftGeometryR14

/-! The source quotient H0/L and its literal ambient cyclic quotient.
The same line is transported by eta.symm, with its value at the original
phi generator retained. All quotient geometry is proved from n and phi. -/
noncomputable section
namespace Feit.CyclicLiftQuotientR14
open CyclicLiftGeometryR14

variable {S : Type*} [Group S] (phi : MulAut S) (L : Subgroup S) (n : S)

def carrier : Subgroup (CyclicAutomorphismAmbient.Ambient phi) :=
  NormalizerCyclicQuotientR14.carrier (lower phi L) (lift phi n)

def generator : carrier phi L n :=
  NormalizerCyclicQuotientR14.generator (lower phi L) (lift phi n)

theorem ambient_cover : CyclicAutomorphismAmbient.normal phi ⊔ carrier phi L n = ⊤ :=
  NormalizerCyclicQuotientR14.ambient_cover _ _ _ (lift_generates phi n)

variable (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))

include hL hn in
theorem lowerNormal : ((lower phi L).subgroupOf (carrier phi L n)).Normal :=
  NormalizerCyclicQuotientR14.normal_in_carrier _ _ (lift_normalizes phi L n hL hn)

variable (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)

include hL hn r horder hfix hpow in
theorem intersection : carrier phi L n ⊓ CyclicAutomorphismAmbient.normal phi = lower phi L :=
  NormalizerCyclicQuotientR14.intersection _ _ _ (lower_le_normal phi L)
    (lift_normalizes phi L n hL hn) (lift_power_mem phi L n r horder hfix hpow)

def eta :
    letI := lowerNormal phi L n hL hn
    carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) ≃*
      CyclicAutomorphismAmbient.Ambient phi ⧸ CyclicAutomorphismAmbient.normal phi := by
  letI := lowerNormal phi L n hL hn
  exact NormalizerCyclicQuotientR14.eta _ _ _ (lift_normalizes phi L n hL hn)
    (lower_le_normal phi L) (lift_power_mem phi L n r horder hfix hpow) (lift_generates phi n)

theorem eta_mk (x : carrier phi L n) :
    letI := lowerNormal phi L n hL hn
    eta phi L n hL hn r horder hfix hpow
      (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n)) x) =
      QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi)
        (x : CyclicAutomorphismAmbient.Ambient phi) := by
  letI := lowerNormal phi L n hL hn
  rfl

theorem eta_generator :
    letI := lowerNormal phi L n hL hn
    eta phi L n hL hn r horder hfix hpow
      (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n)) (generator phi L n)) =
      CyclicAutomorphismAmbient.generator phi := by
  letI := lowerNormal phi L n hL hn
  exact (eta_mk phi L n hL hn r horder hfix hpow (generator phi L n)).trans (lift_quotient phi n)

include r horder hfix hpow in
theorem generator_order :
    letI := lowerNormal phi L n hL hn
    orderOf (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n))
      (generator phi L n)) = r := by
  letI := lowerNormal phi L n hL hn
  rw [← (eta phi L n hL hn r horder hfix hpow).orderOf_eq,
    eta_generator, CyclicAutomorphismAmbient.generator_order, horder]

variable {Z : Type*} [Group Z]

def transportedLine
    (nu : letI := lowerNormal phi L n hL hn
      carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Z) :
    CyclicAutomorphismAmbient.Ambient phi ⧸ CyclicAutomorphismAmbient.normal phi →* Z := by
  letI := lowerNormal phi L n hL hn
  exact nu.comp (eta phi L n hL hn r horder hfix hpow).symm.toMonoidHom

theorem transportedLine_mk
    (nu : letI := lowerNormal phi L n hL hn
      carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Z)
    (x : carrier phi L n) :
    letI := lowerNormal phi L n hL hn
    transportedLine phi L n hL hn r horder hfix hpow nu
      (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi)
        (x : CyclicAutomorphismAmbient.Ambient phi)) =
      nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n)) x) := by
  letI := lowerNormal phi L n hL hn
  change nu ((eta phi L n hL hn r horder hfix hpow).symm
    (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi)
      (x : CyclicAutomorphismAmbient.Ambient phi))) = _
  rw [← eta_mk phi L n hL hn r horder hfix hpow x, MulEquiv.symm_apply_apply]

theorem transportedLine_generator
    (nu : letI := lowerNormal phi L n hL hn
      carrier phi L n ⧸ (lower phi L).subgroupOf (carrier phi L n) →* Z) :
    letI := lowerNormal phi L n hL hn
    transportedLine phi L n hL hn r horder hfix hpow nu (CyclicAutomorphismAmbient.generator phi) =
      nu (QuotientGroup.mk' ((lower phi L).subgroupOf (carrier phi L n)) (generator phi L n)) := by
  letI := lowerNormal phi L n hL hn
  change nu ((eta phi L n hL hn r horder hfix hpow).symm
    (CyclicAutomorphismAmbient.generator phi)) = _
  rw [← eta_generator phi L n hL hn r horder hfix hpow, MulEquiv.symm_apply_apply]

end Feit.CyclicLiftQuotientR14
