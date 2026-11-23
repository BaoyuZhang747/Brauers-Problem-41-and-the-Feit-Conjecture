import Feit.PrescribedCyclicRepresentationR14
import Feit.CyclicAutomorphismAmbient
import Feit.CharacterTransport

/-! The prescribed operator on the literal automorphism semidirect product.
The cyclic quotient and its power relation are derived from the original phi;
the representation, generator operator and coefficient line are unchanged. -/

noncomputable section
namespace Feit.CyclicAutomorphismRepresentationR14

open CyclicAutomorphismAmbient

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (φ : MulAut G) (ρ : Representation K G V)

def generatorElement : Ambient φ := SemidirectProduct.inr (generatorAut φ)

def normalRepresentation : Representation K (normal φ) V :=
  ρ.comp (normalEquiv φ).symm.toMonoidHom

theorem normalRepresentation_apply (n : G) :
    normalRepresentation φ ρ (normalEquiv φ n) = ρ n := by
  change ρ ((normalEquiv φ).symm (normalEquiv φ n)) = ρ n
  rw [MulEquiv.symm_apply_apply]

theorem generator_spans_top :
    Subgroup.zpowers (QuotientGroup.mk' (normal φ) (generatorElement φ)) = ⊤ := by
  apply top_unique
  intro x _
  exact generator_spans φ x

theorem powerElement_eq_one :
    CyclicQuotientActionExtension.powerElement (normal φ) (generatorElement φ) = 1 := by
  apply Subtype.ext
  change (SemidirectProduct.inr (generatorAut φ) : Ambient φ) ^ orderOf (generator φ) = 1
  rw [generator_order, ← map_pow]
  have hf : generatorAut φ ^ orderOf φ = 1 := by
    apply Subtype.ext
    exact pow_orderOf_eq_one φ
  rw [hf, map_one]

variable (C : (Module.End K V)ˣ)
  (hC : ∀ g, C.val * ρ g * C.inv = ρ (φ g))
  (hpow : C ^ orderOf φ = 1)

include hC in
theorem normal_covariance (n : normal φ) :
    C.val * normalRepresentation φ ρ n * C.inv =
      normalRepresentation φ ρ (conjugationAction (normal φ) (generatorElement φ) n) := by
  obtain ⟨g, rfl⟩ := (normalEquiv φ).surjective n
  change C.val * normalRepresentation φ ρ (normalEquiv φ g) * C.inv =
    normalRepresentation φ ρ
      (conjugationAction (normal φ) (SemidirectProduct.inr (generatorAut φ)) (normalEquiv φ g))
  rw [conjugation_generator]
  simpa only [normalRepresentation_apply] using hC g

include hpow in
theorem generator_power :
    C ^ orderOf (QuotientGroup.mk' (normal φ) (generatorElement φ)) =
      (normalRepresentation φ ρ).asGroupHom
        (CyclicQuotientActionExtension.powerElement (normal φ) (generatorElement φ)) := by
  change C ^ orderOf (generator φ) = _
  rw [generator_order, powerElement_eq_one, map_one]
  exact hpow

def representation : Representation K (Ambient φ) V :=
  PrescribedCyclicRepresentationR14.representation (normal φ) (generatorElement φ)
    (normalRepresentation φ ρ) C (normal_covariance φ ρ C hC)
    (generator_spans_top φ) (generator_power φ ρ C hpow)

theorem representation_inl (g : G) :
    representation φ ρ C hC hpow (SemidirectProduct.inl g) = ρ g := by
  change PrescribedCyclicRepresentationR14.representation (normal φ) (generatorElement φ)
    (normalRepresentation φ ρ) C (normal_covariance φ ρ C hC)
    (generator_spans_top φ) (generator_power φ ρ C hpow) (normalEquiv φ g : Ambient φ) = ρ g
  rw [PrescribedCyclicRepresentationR14.representation_subgroup, normalRepresentation_apply]

theorem representation_generator :
    representation φ ρ C hC hpow (generatorElement φ) = C.val :=
  PrescribedCyclicRepresentationR14.representation_generator _ _ _ _ _ _ _

theorem representation_irreducible [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (representation φ ρ C hC hpow) := by
  letI : Representation.IsIrreducible (normalRepresentation φ ρ) :=
    (isIrreducible_comp_iff_of_surjective ρ (normalEquiv φ).symm.toMonoidHom
      (normalEquiv φ).symm.surjective).mpr inferInstance
  exact PrescribedCyclicRepresentationR14.representation_irreducible _ _ _ _ _ _ _

variable (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V) (ν : Ambient φ ⧸ normal φ →* Kˣ)

theorem representation_semilinear_return
    (hρ : ∀ g x, S (ρ g x) = ρ g (S x))
    (hCS : ∀ x, S (C.val x) = (ν (generator φ) : K) • C.val (S x))
    (a : Ambient φ) (x : V) :
    S (representation φ ρ C hC hpow a x) =
      (ν (QuotientGroup.mk' (normal φ) a) : K) • representation φ ρ C hC hpow a (S x) := by
  apply PrescribedCyclicRepresentationR14.representation_semilinear_return
    (normal φ) (generatorElement φ) (normalRepresentation φ ρ) C
    (normal_covariance φ ρ C hC) (generator_spans_top φ) (generator_power φ ρ C hpow)
    σ S ν _ hCS a x
  intro n y
  exact hρ ((normalEquiv φ).symm n) y

end Feit.CyclicAutomorphismRepresentationR14
