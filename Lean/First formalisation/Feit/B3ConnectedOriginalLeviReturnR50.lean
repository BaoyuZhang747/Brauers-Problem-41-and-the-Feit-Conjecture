import Feit.B3ConnectedOriginalLeviUpperR50

/-! The original SO5 quotient return is transported to the actual B3 Levi
carrier by its prescribed generator. Equal field orders give the canonical
cyclic quotient map; the same semilinear operator acts on the rational twist.
The value at the original field generator is retained exactly. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalLeviReturnR50
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3ConnectedOriginalLeviUpperR50
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G H V : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V]
  (phi : MulAut G) (L : Subgroup G) (hL : L.map phi.toMonoidHom=L)
  (psi : MulAut H) (horder : orderOf psi=orderOf phi)

def fieldQuotient : Ambient phi ⧸ normal phi ≃* Ambient psi ⧸ normal psi :=
  mulEquivOfOrderOfEq (generator_spans phi) (generator_spans psi)
    (by rw [generator_order,generator_order,horder])

theorem fieldQuotient_generator :
    fieldQuotient phi psi horder (generator phi)=generator psi :=
  mulEquivOfOrderOfEq_apply_gen _ _ _

def leviLine (nu : Ambient psi ⧸ normal psi →* ℂˣ) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* ℂˣ := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  exact nu.comp ((CyclicLiftQuotientR14.eta phi L 1 hL (Subgroup.one_mem _)
    (orderOf phi) rfl (map_one phi) (by simpa only [one_pow] using L.one_mem)).trans
      (fieldQuotient phi psi horder)).toMonoidHom

theorem leviLine_generator (nu : Ambient psi ⧸ normal psi →* ℂˣ) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    leviLine phi L hL psi horder nu (QuotientGroup.mk'
      ((lower phi L).subgroupOf (carrier phi L 1)) (CyclicLiftQuotientR14.generator phi L 1))=
        nu (generator psi) := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  change nu (fieldQuotient phi psi horder
    (CyclicLiftQuotientR14.eta phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
      (map_one phi) (by simpa only [one_pow] using L.one_mem) _))=_
  rw [CyclicLiftQuotientR14.eta_generator,fieldQuotient_generator]

variable (pi : L →* H)
  (hpi : ∀ l, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l)=psi (pi l))
  (tau : Representation ℂ H V) (X : Representation ℂ (Ambient psi) V)
  (hX : ∀ h, X (SemidirectProduct.inl h)=tau h)
  (epsilon : L →* ℂˣ)
  (hepsilon : ∀ l, epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l)=epsilon l)
  (hrat : ∀ l, ∃ c : ℚ, (epsilon l : ℂ)=(c : ℂ))
  (sigma : ℂ ≃ₐ[ℚ] ℂ)
local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv
variable (A : V ≃ₛₗ[sigma.toRingEquiv.toRingHom] V)
  (nu : Ambient psi ⧸ normal psi →* ℂˣ)
  (hreturn : ∀ a x, A (X a x)=(nu (QuotientGroup.mk' (normal psi) a) : ℂ) • X a (A x))

include hX hrat hreturn in
theorem original_levis_same_return (a : carrier phi L 1) (x : V) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    A (originalLeviUpper phi L hL pi psi hpi horder tau X hX epsilon hepsilon a x)=
      (leviLine phi L hL psi horder nu (QuotientGroup.mk'
        ((lower phi L).subgroupOf (carrier phi L 1)) a) : ℂ) •
          originalLeviUpper phi L hL pi psi hpi horder tau X hX epsilon hepsilon a (A x) := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  apply CyclicLeviPrescribedRepresentationR29.representation_semilinear_return
    phi L hL (originalLambda L pi tau epsilon) (originalGenerator psi X)
    (original_covariance phi L hL pi psi hpi tau X hX epsilon hepsilon)
    (original_period phi psi horder X) sigma.toRingEquiv A
    (leviLine phi L hL psi horder nu) _ _ a x
  · intro l v
    obtain ⟨c,hc⟩ := hrat l
    have ht := hreturn (SemidirectProduct.inl (pi l)) v
    have hq : QuotientGroup.mk' (normal psi) (SemidirectProduct.inl (pi l))=1 :=
      (QuotientGroup.eq_one_iff _).mpr (normalEquiv psi (pi l)).property
    rw [hq,map_one,Units.val_one,one_smul,hX] at ht
    change A ((epsilon l : ℂ) • tau (pi l) v)=
      (epsilon l : ℂ) • tau (pi l) (A v)
    rw [hc,A.map_smulₛₗ]
    change sigma (c : ℂ) • A (tau (pi l) v)=(c : ℂ) • tau (pi l) (A v)
    have hs : sigma (c : ℂ)=(c : ℂ) := sigma.commutes c
    rw [hs,ht]
  · intro v
    rw [leviLine_generator]
    exact hreturn (generatorElement psi) v

set_option pp.maxSteps 20000 in
#check fieldQuotient
set_option pp.maxSteps 20000 in
#check fieldQuotient_generator
set_option pp.maxSteps 20000 in
#check leviLine
set_option pp.maxSteps 20000 in
#check leviLine_generator
set_option pp.maxSteps 20000 in
#check original_levis_same_return
end Feit.B3ConnectedOriginalLeviReturnR50
