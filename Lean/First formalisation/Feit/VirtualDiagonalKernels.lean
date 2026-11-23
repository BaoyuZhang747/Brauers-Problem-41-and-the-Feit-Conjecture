import Feit.VirtualDiagonalCentralizer

/-! Actual N and N intersection H coordinates for the virtual-centralizer fibre product. -/

noncomputable section
namespace Feit.VirtualDiagonalCentralizer

variable {A : Type*} [Group A] (N H : Subgroup A) [N.Normal]

theorem subgroupProjection_surjective (hcover : N ⊔ H = ⊤) :
    Function.Surjective (subgroupProjection N H) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  have ha : a ∈ N ⊔ H := by rw [hcover]; trivial
  obtain ⟨n, hn, h, hh, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ha
  refine ⟨⟨h, hh⟩, ?_⟩
  change QuotientGroup.mk' N h = QuotientGroup.mk' N (n * h)
  have he : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
  rw [map_mul, he, one_mul]

theorem subgroupProjection_ker : (subgroupProjection N H).ker = N.subgroupOf H := by
  ext h
  exact QuotientGroup.eq_one_iff (h : A)

def upperKernelEquiv : (quotientProjection N).ker ≃* N :=
  MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)

def lowerKernelEquiv : (subgroupProjection N H).ker ≃* N.subgroupOf H :=
  MulEquiv.subgroupCongr (subgroupProjection_ker N H)

@[simp] theorem upperKernelEquiv_coe (n : (quotientProjection N).ker) :
    (upperKernelEquiv N n : A) = (n : A) := rfl

@[simp] theorem lowerKernelEquiv_coe (m : (subgroupProjection N H).ker) :
    (lowerKernelEquiv N H m : H) = (m : H) := rfl

/-- The normal kernel is literally the product of the source groups N and M. -/
def normalProductEquiv : (N × N.subgroupOf H) ≃*
    VirtualFiberProduct.normal (quotientProjection N) (subgroupProjection N H) :=
  ((upperKernelEquiv N).symm.prodCongr (lowerKernelEquiv N H).symm).trans
    (VirtualFiberProduct.normalEquiv (quotientProjection N) (subgroupProjection N H))

def normalProductInclusion : (N × N.subgroupOf H) →* Ambient N H :=
  (VirtualFiberProduct.normal (quotientProjection N) (subgroupProjection N H)).subtype.comp
    (normalProductEquiv N H).toMonoidHom

@[simp] theorem normalProductInclusion_fst (x : N × N.subgroupOf H) :
    VirtualFiberProduct.fst (quotientProjection N) (subgroupProjection N H)
      (normalProductInclusion N H x) = (x.1 : A) := rfl

@[simp] theorem normalProductInclusion_snd (x : N × N.subgroupOf H) :
    VirtualFiberProduct.snd (quotientProjection N) (subgroupProjection N H)
      (normalProductInclusion N H x) = (x.2 : H) := rfl

theorem normalProductInclusion_injective : Function.Injective (normalProductInclusion N H) :=
  Subtype.val_injective.comp (normalProductEquiv N H).injective

theorem normalProductInclusion_range : (normalProductInclusion N H).range =
    VirtualFiberProduct.normal (quotientProjection N) (subgroupProjection N H) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (normalProductEquiv N H y).property
  · intro hx
    obtain ⟨y, hy⟩ := (normalProductEquiv N H).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

end Feit.VirtualDiagonalCentralizer
