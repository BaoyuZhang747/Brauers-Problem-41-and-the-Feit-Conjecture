import Feit.HigherBSingletonOriginalOmegaR55
import Feit.OuterActions

/-! The registered original odd-B canonical automorphism dictionary on the
SAME split-Q coordinate model. Its base is explicitly the prime field,
the dimension is 9+2*r, and odd characteristic is retained. The cited
canonical equivalence preserves the SO inner action and positive p-Frobenius.
Their generation of the actual semidirect product proves that this map is
literal conjugation on the constructed Omega subgroup. Thus faithfulness,
full action and the ambient centralizer are outputs, not extra premises.

This does not construct an inhabitant of the published canonical dictionary,
identify a Spin cover or its chosen character, or supply Jordan/series data.
Those original applications remain INTERNAL; no arbitrary ambient group or
arbitrary normal subgroup is substituted for this coordinate model. -/
noncomputable section
open scoped Classical MatrixGroups
set_option Elab.async false
namespace Feit.HigherBSingletonCanonicalActorR55
open HigherBSingletonSplitOrthogonalR55
open HigherBSingletonOrthogonalFieldModelR55 HigherBSingletonOriginalOmegaR55

private theorem conjugation_value {G : Type*} [Group G]
    (S : Subgroup G) [S.Normal] (x : G) (s : S) (v : G)
    (hs : (s : G) = v) :
    (conjugationAction S x s : G) = x * v * x⁻¹ := by
  rw [conjugationAction_apply_coe, hs]

private theorem mapped_conjugation {G H : Type*} [Group G] [Group H]
    (i : H →* G) (x t a : H) (ha : a = x * t * x⁻¹) :
    i x * i t * (i x)⁻¹ = i a := by
  rw [ha, map_mul, map_mul, map_inv]

private theorem cyclic_generator_value {D : Type*} [Group D]
    (f : MulAut D) (t : D) :
    (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut f) :
      CyclicAutomorphismAmbient.Ambient f) * SemidirectProduct.inl t *
      (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut f))⁻¹ =
      SemidirectProduct.inl (f t) :=
  congrArg Subtype.val (CyclicAutomorphismAmbient.conjugation_generator f t)

variable (p : ℕ) [Fact p.Prime]
  (k : Type) [Field k] [Finite k] [Algebra (ZMod p) k]
  [Algebra.IsAlgebraic (ZMod p) k] (r : ℕ)

local instance omegaNormal : (omega k r (ZMod p)).Normal :=
  omega_normal k r (ZMod p)

/-- The same matrix commutator subgroup and its literal image under inl. -/
def omegaEquiv : omegaSO k r ≃* omega k r (ZMod p) :=
  (omegaSO k r).equivMapOfInjective
    (SemidirectProduct.inl : specialOrthogonal k r →* Model k r (ZMod p))
    SemidirectProduct.inl_injective

variable (canonical : Model k r (ZMod p) ≃* MulAut (omegaSO k r))

/-- Transport only the carrier of the precise published canonical action. -/
def canonicalEquiv : Model k r (ZMod p) ≃* MulAut (omega k r (ZMod p)) :=
  canonical.trans (MulAut.congr (omegaEquiv p k r))

private theorem canonicalEquiv_apply (x : Model k r (ZMod p)) (s : omegaSO k r) :
    canonicalEquiv p k r canonical x (omegaEquiv p k r s) =
      omegaEquiv p k r (canonical x s) := by
  change omegaEquiv p k r (canonical x
    ((omegaEquiv p k r).symm (omegaEquiv p k r s))) =
      omegaEquiv p k r (canonical x s)
  rw [MulEquiv.symm_apply_apply]

variable (hodd : p ≠ 2)
  (hinner : ∀ (d : specialOrthogonal k r) (s : omegaSO k r),
    (canonical (SemidirectProduct.inl d) s : specialOrthogonal k r) =
      d * (s : specialOrthogonal k r) * d⁻¹)
  (hfield : ∀ s : omegaSO k r,
    (canonical (phi k r (ZMod p)) s : specialOrthogonal k r) =
      fieldAutomorphism k r (ZMod p) (s : specialOrthogonal k r))

include hinner in
private theorem conjugation_inner (d : specialOrthogonal k r) :
    conjugationAction (omega k r (ZMod p)) (SemidirectProduct.inl d) =
      canonicalEquiv p k r canonical (SemidirectProduct.inl d) := by
  apply MulEquiv.ext
  intro s
  obtain ⟨t, rfl⟩ := (omegaEquiv p k r).surjective s
  apply Subtype.ext
  have hcan :
      (canonicalEquiv p k r canonical (SemidirectProduct.inl d)
        (omegaEquiv p k r t) : Model k r (ZMod p)) =
      SemidirectProduct.inl (canonical (SemidirectProduct.inl d) t).val :=
    congrArg Subtype.val
      (canonicalEquiv_apply p k r canonical (SemidirectProduct.inl d) t)
  calc
    _ = SemidirectProduct.inl d * SemidirectProduct.inl t.val *
        (SemidirectProduct.inl d)⁻¹ :=
      conjugation_value (omega k r (ZMod p)) (SemidirectProduct.inl d)
        (omegaEquiv p k r t) (SemidirectProduct.inl t.val) rfl
    _ = SemidirectProduct.inl (canonical (SemidirectProduct.inl d) t).val :=
      mapped_conjugation
        (SemidirectProduct.inl : specialOrthogonal k r →* Model k r (ZMod p))
        d t.val (canonical (SemidirectProduct.inl d) t).val (hinner d t)
    _ = _ := hcan.symm

include hfield in
private theorem conjugation_field :
    conjugationAction (omega k r (ZMod p)) (phi k r (ZMod p)) =
      canonicalEquiv p k r canonical (phi k r (ZMod p)) := by
  apply MulEquiv.ext
  intro s
  obtain ⟨t, rfl⟩ := (omegaEquiv p k r).surjective s
  apply Subtype.ext
  have hcan :
      (canonicalEquiv p k r canonical (phi k r (ZMod p))
        (omegaEquiv p k r t) : Model k r (ZMod p)) =
      SemidirectProduct.inl (canonical (phi k r (ZMod p)) t).val :=
    congrArg Subtype.val
      (canonicalEquiv_apply p k r canonical (phi k r (ZMod p)) t)
  calc
    _ = phi k r (ZMod p) * SemidirectProduct.inl t.val *
        (phi k r (ZMod p))⁻¹ :=
      conjugation_value (omega k r (ZMod p)) (phi k r (ZMod p))
        (omegaEquiv p k r t) (SemidirectProduct.inl t.val) rfl
    _ = SemidirectProduct.inl (fieldAutomorphism k r (ZMod p) t.val) :=
      cyclic_generator_value (fieldAutomorphism k r (ZMod p)) t.val
    _ = SemidirectProduct.inl (canonical (phi k r (ZMod p)) t).val :=
      congrArg
        (SemidirectProduct.inl : specialOrthogonal k r →* Model k r (ZMod p))
        (hfield t).symm
    _ = _ := hcan.symm

include hodd hinner hfield in
/-- Agreement on SO and the actual prime-field generator determines the action. -/
theorem conjugation_eq_canonical :
    conjugationAction (omega k r (ZMod p)) =
      (canonicalEquiv p k r canonical).toMonoidHom := by
  let L := (conjugationAction (omega k r (ZMod p))).eqLocus
    (canonicalEquiv p k r canonical).toMonoidHom
  have hD : normal k r (ZMod p) ≤ L := by
    intro x hx
    obtain ⟨d, hd⟩ := (CyclicAutomorphismAmbient.normalEquiv
      (fieldAutomorphism k r (ZMod p))).surjective ⟨x, hx⟩
    have hdv : (SemidirectProduct.inl d : Model k r (ZMod p)) = x :=
      congrArg Subtype.val hd
    rw [← hdv]
    change conjugationAction (omega k r (ZMod p)) (SemidirectProduct.inl d) =
      canonicalEquiv p k r canonical (SemidirectProduct.inl d)
    exact conjugation_inner p k r canonical hinner d
  have hphi : phi k r (ZMod p) ∈ L := by
    change conjugationAction (omega k r (ZMod p)) (phi k r (ZMod p)) =
      canonicalEquiv p k r canonical (phi k r (ZMod p))
    exact conjugation_field p k r canonical hfield
  have htop : (⊤ : Subgroup (Model k r (ZMod p))) ≤ L := by
    rw [← (normal_complement k r (ZMod p)).sup_eq_top]
    exact sup_le hD (Subgroup.zpowers_le.mpr hphi)
  apply MonoidHom.ext
  intro x
  exact htop (Subgroup.mem_top x)

include hodd hinner hfield in
theorem conjugation_injective :
    Function.Injective (conjugationAction (omega k r (ZMod p))) := by
  rw [conjugation_eq_canonical p k r canonical hodd hinner hfield]
  exact (canonicalEquiv p k r canonical).injective

include hodd hinner hfield in
theorem conjugation_surjective :
    Function.Surjective (conjugationAction (omega k r (ZMod p))) := by
  rw [conjugation_eq_canonical p k r canonical hodd hinner hfield]
  exact (canonicalEquiv p k r canonical).surjective

include hodd hinner hfield in
/-- The actual ambient centralizer is trivial on this same Omega subgroup. -/
theorem centralizer_eq_bot :
    Subgroup.centralizer (omega k r (ZMod p) : Set (Model k r (ZMod p))) = ⊥ := by
  rw [← conjugationAction_ker]
  exact (conjugationAction (omega k r (ZMod p))).ker_eq_bot_iff.mpr
    (conjugation_injective p k r canonical hodd hinner hfield)

end Feit.HigherBSingletonCanonicalActorR55
