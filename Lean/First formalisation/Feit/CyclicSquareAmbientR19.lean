import Feit.CyclicAutomorphismRepresentationR14

/-! The actual square subgroup inside the original cyclic automorphism ambient
group, with its original quotient character restricted along the inclusion.
Covariance and period for the squared operator are derived, not assumed. -/

noncomputable section
namespace Feit.CyclicSquareAmbientR19

open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {G : Type*} [Group G] (φ : MulAut G)

def automorphismInclusion : Subgroup.zpowers (φ ^ 2) →* Subgroup.zpowers φ :=
  Subgroup.inclusion
    (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers φ 2))

def inclusion : Ambient (φ ^ 2) →* Ambient φ :=
  SemidirectProduct.map (MonoidHom.id G) (automorphismInclusion φ)
    (fun _ => rfl)

theorem inclusion_injective : Function.Injective (inclusion φ) := by
  intro a b h
  apply SemidirectProduct.ext
  · exact congrArg (fun x : Ambient φ => x.left) h
  · apply Subtype.ext
    exact congrArg (fun x : Ambient φ => (x.right : MulAut G)) h

@[simp] theorem inclusion_inl (g : G) :
    inclusion φ (SemidirectProduct.inl g) = SemidirectProduct.inl g := by
  exact SemidirectProduct.map_inl _ _ _ g

theorem inclusion_generator :
    inclusion φ (generatorElement (φ ^ 2)) = generatorElement φ ^ 2 := by
  change SemidirectProduct.inr (automorphismInclusion φ (generatorAut (φ ^ 2))) =
    (SemidirectProduct.inr (generatorAut φ) : Ambient φ) ^ 2
  rw [← map_pow]
  apply congrArg SemidirectProduct.inr
  apply Subtype.ext
  rfl

/-- A literal subgroup of the original ambient group, not a new inertia claim. -/
def squareSubgroup : Subgroup (Ambient φ) := (inclusion φ).range

theorem mem_squareSubgroup (a : Ambient φ) :
    a ∈ squareSubgroup φ ↔ (a.right : MulAut G) ∈ Subgroup.zpowers (φ ^ 2) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.right.property
  · intro h
    refine ⟨⟨a.left, ⟨(a.right : MulAut G), h⟩⟩, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · apply Subtype.ext
      rfl

def squareEquiv : Ambient (φ ^ 2) ≃* squareSubgroup φ :=
  MonoidHom.ofInjective (inclusion_injective φ)

@[simp] theorem squareEquiv_val (a : Ambient (φ ^ 2)) :
    (squareEquiv φ a : Ambient φ) = inclusion φ a := rfl

def quotientInclusion : Ambient (φ ^ 2) ⧸ normal (φ ^ 2) →* Ambient φ ⧸ normal φ :=
  (quotientEquiv φ).symm.toMonoidHom.comp
    ((automorphismInclusion φ).comp (quotientEquiv (φ ^ 2)).toMonoidHom)

theorem quotientInclusion_mk (a : Ambient (φ ^ 2)) :
    quotientInclusion φ (QuotientGroup.mk' (normal (φ ^ 2)) a) =
      QuotientGroup.mk' (normal φ) (inclusion φ a) := by
  apply (quotientEquiv φ).injective
  change quotientEquiv φ ((quotientEquiv φ).symm
    (automorphismInclusion φ (quotientEquiv (φ ^ 2)
      (QuotientGroup.mk' (normal (φ ^ 2)) a)))) = (inclusion φ a).right
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem quotientInclusion_generator :
    quotientInclusion φ (generator (φ ^ 2)) = generator φ ^ 2 := by
  rw [generator, quotientInclusion_mk]
  change QuotientGroup.mk' (normal φ) (inclusion φ (generatorElement (φ ^ 2))) =
    generator φ ^ 2
  rw [inclusion_generator, map_pow]
  rfl

def restrictedCharacter {K : Type*} [Monoid K]
    (ν : Ambient φ ⧸ normal φ →* K) :
    Ambient (φ ^ 2) ⧸ normal (φ ^ 2) →* K :=
  ν.comp (quotientInclusion φ)

theorem restrictedCharacter_generator {K : Type*} [Monoid K]
    (ν : Ambient φ ⧸ normal φ →* K) :
    restrictedCharacter φ ν (generator (φ ^ 2)) = ν (generator φ) ^ 2 := by
  change ν (quotientInclusion φ (generator (φ ^ 2))) = _
  rw [quotientInclusion_generator, map_pow]

theorem square_period {H : Type*} [Group H] (D : H)
    (hD : D ^ orderOf φ = 1) : (D ^ 2) ^ orderOf (φ ^ 2) = 1 := by
  have hd : orderOf φ ∣ 2 * orderOf (φ ^ 2) :=
    orderOf_dvd_of_pow_eq_one (by
      rw [pow_mul]
      exact pow_orderOf_eq_one (φ ^ 2))
  obtain ⟨k, hk⟩ := hd
  rw [← pow_mul, hk, pow_mul, hD, one_pow]

theorem square_order_even (hfour : 4 ∣ orderOf φ) :
    2 ∣ orderOf (φ ^ 2) := by
  have htwo : 2 ∣ orderOf φ := dvd_trans (by decide : 2 ∣ 4) hfour
  rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) htwo]
  exact (Nat.dvd_div_iff_mul_dvd htwo).mpr hfour

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (D : (Module.End K V)ˣ)

theorem square_covariance
    (hD : ∀ g, D.val * ρ g * D.inv = ρ (φ g)) (g : G) :
    (D ^ 2).val * ρ g * (D ^ 2).inv = ρ ((φ ^ 2) g) := by
  have h := congrArg (fun T : Module.End K V => D.val * T * D.inv) (hD g)
  rw [hD (φ g)] at h
  simp only [pow_two]
  change (D.val * D.val) * ρ g * (D.inv * D.inv) = ρ (φ (φ g))
  simpa only [mul_assoc] using h

theorem square_return (σ : K →+* K) (S : V →ₛₗ[σ] V)
    (ν : Ambient φ ⧸ normal φ →* Kˣ)
    (hD : ∀ x, S (D.val x) = (ν (generator φ) : K) • D.val (S x)) (x : V) :
    S ((D ^ 2).val x) =
      (restrictedCharacter φ ν (generator (φ ^ 2)) : K) • (D ^ 2).val (S x) := by
  rw [restrictedCharacter_generator]
  simp only [pow_two]
  change S (D.val (D.val x)) =
    ((ν (generator φ) : K) * (ν (generator φ) : K)) • D.val (D.val (S x))
  rw [hD, hD, map_smul, smul_smul]

end Feit.CyclicSquareAmbientR19
