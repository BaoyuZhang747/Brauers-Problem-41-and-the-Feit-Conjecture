import Feit.CentralCocycleExtension

/-! Actual embedded normal subgroup and full preimage geometry in the common cocycle cover. -/

noncomputable section
namespace Feit.CentralCocycleExtension
variable {A Z : Type*} [Group A] [CommGroup Z] (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z)

def normalEquiv : N ≃* normal N α := MonoidHom.ofInjective (normalInclusion_injective N α)

@[simp] theorem normalEquiv_coe (n : N) : (normalEquiv N α n : Extension N α) = normalInclusion N α n := rfl

theorem centralInclusion_injective : Function.Injective (centralInclusion N α) := by
  intro x y he
  exact congrArg Extension.scalar he

theorem centralInclusion_range : (centralInclusion N α).range = (projection N α).ker := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hx
    refine ⟨x.scalar, ?_⟩
    apply Extension.ext
    · rfl
    · exact hx.symm

def lower (H : Subgroup A) : Subgroup (Extension N α) := H.comap (projection N α)

@[simp] theorem mem_lower (H : Subgroup A) (x : Extension N α) :
    x ∈ lower N α H ↔ x.base ∈ H := Iff.rfl

def lowerProjection (H : Subgroup A) : lower N α H →* H where
  toFun x := ⟨x.val.base, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem lowerProjection_surjective (H : Subgroup A) :
    Function.Surjective (lowerProjection N α H) := fun h => ⟨⟨⟨1, h⟩, h.property⟩, rfl⟩

theorem normal_sup_lower (H : Subgroup A) (hcover : N ⊔ H = ⊤) :
    normal N α ⊔ lower N α H = ⊤ := by
  apply top_unique
  intro x _
  have hx : x.base ∈ N ⊔ H := by rw [hcover]; trivial
  obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  let n' : N := ⟨n, hn⟩
  let h' : Extension N α := ⟨x.scalar, h⟩
  have hp : normalInclusion N α n' * h' = x := by
    apply Extension.ext
    · have hqn : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
      change 1 * x.scalar * α (QuotientGroup.mk' N n) (QuotientGroup.mk' N h) = x.scalar
      rw [hqn, α.one_left, one_mul, mul_one]
    · exact he
  rw [← hp]
  exact Subgroup.mul_mem_sup ⟨n', rfl⟩ hh

/-- The intersection is the image of the actual N intersection H. -/
theorem normal_inf_lower (H : Subgroup A) :
    normal N α ⊓ lower N α H = (H.subgroupOf N).map (normalInclusion N α) := by
  ext x
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, rfl⟩, hn⟩

theorem centralizer_normal_le_lower (H : Subgroup A)
    (hC : Subgroup.centralizer (N : Set A) ≤ H) :
    Subgroup.centralizer (normal N α : Set (Extension N α)) ≤ lower N α H := by
  rw [centralizer_normal]
  exact Subgroup.comap_mono hC

/-- Pairing two coefficient cocycles gives exactly the manuscript's common cover. -/
abbrev CommonExtension {μ : Type*} [CommGroup μ]
    (α₁ α₂ : NormalizedCentralCocycle (A ⧸ N) μ) := Extension N (α₁.prod α₂)

theorem common_mul {μ : Type*} [CommGroup μ]
    (α₁ α₂ : NormalizedCentralCocycle (A ⧸ N) μ)
    (x y : CommonExtension N α₁ α₂) :
    ((x * y).scalar.1, (x * y).scalar.2, (x * y).base) =
      (x.scalar.1 * y.scalar.1 * α₁ (QuotientGroup.mk' N x.base) (QuotientGroup.mk' N y.base),
       x.scalar.2 * y.scalar.2 * α₂ (QuotientGroup.mk' N x.base) (QuotientGroup.mk' N y.base),
       x.base * y.base) := rfl

end Feit.CentralCocycleExtension
