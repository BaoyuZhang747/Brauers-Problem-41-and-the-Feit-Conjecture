import Feit.E6ProperLeviO8KernelActionR43

/-! Original E6 O8 kernel, e6_proper_levi.tex:407--434. H is the actual
supplement inside the character stabilizer. P is the larger stabilizer
of the chosen Levi/series pair. Pure graph words are required to lie
only in P; they need not preserve chi or belong to H. Removing the
graph coordinate inside P derives the regular-Levi coordinate of every
element of the actual kernel H -> E/Gamma. -/

noncomputable section
set_option Elab.async false
namespace Feit.E6O8OriginalKernelCoordinatesR44

variable {V E : Type*} [Group V] [Group E] (rho : E →* MulAut V)
  (Gamma : Subgroup E) [Gamma.Normal] (H : Subgroup (V ⋊[rho] E))

/-- The actual field quotient map of the original supplement. -/
def fieldProjection : H →* E ⧸ Gamma :=
  (QuotientGroup.mk' Gamma).comp (SemidirectProduct.rightHom.comp H.subtype)

abbrev kernel : Subgroup H := (fieldProjection rho Gamma H).ker

/-- Retain the original regular and outer coordinates without choosing a section. -/
def coordinates : kernel rho Gamma H →* V ⋊[rho] E :=
  H.subtype.comp (kernel rho Gamma H).subtype

theorem right_mem (b : kernel rho Gamma H) : (coordinates rho Gamma H b).right ∈ Gamma := by
  have hb := b.property
  change QuotientGroup.mk' Gamma b.val.val.right = 1 at hb
  exact (QuotientGroup.eq_one_iff _).mp hb

/-- Remove the graph part in the larger pair stabilizer P. The remaining
regular element lies in the same selected regular Levi L. -/
theorem left_mem
    (P : Subgroup (V ⋊[rho] E)) (L : Subgroup V) (hHP : H ≤ P)
    (hgraph : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
    (hinner : ∀ v : V, (SemidirectProduct.inl v : V ⋊[rho] E) ∈ P → v ∈ L)
    (b : kernel rho Gamma H) : (coordinates rho Gamma H b).left ∈ L := by
  have hb : coordinates rho Gamma H b ∈ P := hHP b.val.property
  have hg : (SemidirectProduct.inr (coordinates rho Gamma H b).right : V ⋊[rho] E) ∈ P :=
    hgraph _ (right_mem rho Gamma H b)
  have hin : (SemidirectProduct.inl (coordinates rho Gamma H b).left : V ⋊[rho] E) ∈ P := by
    have he : coordinates rho Gamma H b *
        (SemidirectProduct.inr (coordinates rho Gamma H b).right)⁻¹ =
        SemidirectProduct.inl (coordinates rho Gamma H b).left := by
      calc
        _ = (SemidirectProduct.inl (coordinates rho Gamma H b).left *
            SemidirectProduct.inr (coordinates rho Gamma H b).right) *
              (SemidirectProduct.inr (coordinates rho Gamma H b).right)⁻¹ :=
          congrArg (fun z => z * (SemidirectProduct.inr (coordinates rho Gamma H b).right)⁻¹)
            (SemidirectProduct.inl_left_mul_inr_right (coordinates rho Gamma H b)).symm
        _ = _ := mul_inv_cancel_right _ _
    rw [← he]
    exact P.mul_mem hb (P.inv_mem hg)
  exact hinner _ hin

/-- Original scalar elements embed in the actual kernel; the same map
also applies to any specified normal subgroup of the regular group. -/
def scalarInclusion (C : Subgroup V)
    (hCH : ∀ c : C, (SemidirectProduct.inl c.val : V ⋊[rho] E) ∈ H) :
    C →* kernel rho Gamma H where
  toFun c := ⟨⟨SemidirectProduct.inl c.val, hCH c⟩, by
    change QuotientGroup.mk' Gamma (SemidirectProduct.inl c.val : V ⋊[rho] E).right = 1
    change QuotientGroup.mk' Gamma 1 = 1
    exact map_one _⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one SemidirectProduct.inl
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul SemidirectProduct.inl a.val b.val

@[simp] theorem scalar_coordinates (C : Subgroup V)
    (hCH : ∀ c : C, (SemidirectProduct.inl c.val : V ⋊[rho] E) ∈ H) (c : C) :
    coordinates rho Gamma H (scalarInclusion rho Gamma H C hCH c) =
      SemidirectProduct.inl c.val := rfl

end Feit.E6O8OriginalKernelCoordinatesR44
