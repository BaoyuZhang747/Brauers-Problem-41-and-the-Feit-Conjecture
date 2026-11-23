import Feit.OrdinaryCharacterAction

/-! Universal inverse-pullback covariance and preservation of a lower series
form actual subgroups. Their closure is stronger than a fixedness equivalence
for one selected character pair, which need not be closed under products. -/
noncomputable section
namespace Feit.CharacterCovarianceSubgroupR8
variable (N M : Type) [Group N] [Group M]
  (R : Irr M → N → ℂ) (S : Set (Irr M))

def covariance : Subgroup (MulAut N × MulAut M) where
  carrier := {a | ∀beta g,R (Irr.automorphism a.2 beta) g=R beta (a.1.symm g)}
  one_mem' := by
    intro beta g
    change R (Irr.automorphism 1 beta) g=R beta g
    rw [Irr.automorphism_one]
  mul_mem' := by
    intro a b ha hb beta g
    change R (Irr.automorphism (a.2*b.2) beta) g=_
    rw [Irr.automorphism_mul,ha,hb]
    rfl
  inv_mem' := by
    intro a ha beta g
    have h := ha (Irr.automorphism a.2⁻¹ beta) (a.1 g)
    rw [←Irr.automorphism_mul,mul_inv_cancel,Irr.automorphism_one] at h
    change R (Irr.automorphism a.2⁻¹ beta) g=R beta (a.1 g)
    simpa only [MulEquiv.symm_apply_apply] using h.symm

def seriesPreserving : Subgroup (MulAut N × MulAut M) where
  carrier := {a | ∀beta,beta∈S ↔Irr.automorphism a.2 beta∈S}
  one_mem' := by
    intro beta
    change beta∈S ↔Irr.automorphism 1 beta∈S
    rw [Irr.automorphism_one]
  mul_mem' := by
    intro a b ha hb beta
    change beta∈S ↔Irr.automorphism (a.2*b.2) beta∈S
    rw [Irr.automorphism_mul]
    exact (hb beta).trans (ha _)
  inv_mem' := by
    intro a ha beta
    have h := ha (Irr.automorphism a.2⁻¹ beta)
    rw [←Irr.automorphism_mul,mul_inv_cancel,Irr.automorphism_one] at h
    exact h.symm

def compatible : Subgroup (MulAut N × MulAut M) :=
  covariance N M R ⊓ seriesPreserving N M S

theorem fixed_iff (a : compatible N M R S) (chi : Irr N) (beta : Irr M)
    (hbeta : beta∈S) (heq : ∀g,chi g=R beta g)
    (hunique : ∀gamma,gamma∈S →(∀g,chi g=R gamma g) →gamma=beta) :
    Irr.automorphism a.val.1 chi=chi ↔Irr.automorphism a.val.2 beta=beta := by
  have ht (g : N) : Irr.automorphism a.val.1 chi g=R (Irr.automorphism a.val.2 beta) g := by
    rw [Irr.automorphism_apply,heq,←a.property.1 beta g]
  constructor
  · intro hfix
    apply hunique _ ((a.property.2 beta).mp hbeta)
    intro g
    simpa only [hfix] using ht g
  · intro hfix
    ext g
    have h := ht g
    rw [hfix] at h
    exact h.trans (heq g).symm

theorem generated_compatible {G : Type*} [Group G]
    (a : G →* (MulAut N × MulAut M)) (H : Subgroup G) (T : Set G)
    (hH : ∀x∈H,a x∈compatible N M R S)
    (hT : ∀x∈T,a x∈compatible N M R S) :
    H⊔Subgroup.closure T≤(compatible N M R S).comap a := by
  exact sup_le hH ((Subgroup.closure_le _).mpr hT)

end Feit.CharacterCovarianceSubgroupR8
