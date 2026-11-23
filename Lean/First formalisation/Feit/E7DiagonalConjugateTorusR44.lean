import Feit.E7DiagonalOriginalTorusActionR44

/-! Same-b transport of the actual prime-Levi/diagonal-torus intersection.
OriginalLower supplies hbase from the literal matrix centre/order argument.
The group-only transport keeps that concrete range opaque during elaboration.
The finite gate is transported by the literal fixed-point inl. -/

noncomputable section
namespace Feit.E7DiagonalConjugateTorusR44
open E7DiagonalOriginalTorusActionR44 EndomorphismFixedPeriodR11

variable {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r)
  (C LP T0 : Subgroup X) [IsMulCommutative LP]
  (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (hLP : ∀ l : LP, sigma l.val = l.val) (hbase : Disjoint LP T0)

include hcentral hbase in
theorem conjugate_disjoint (n : LP) (b : X) (hb : b ∈ C)
    (hLang : b⁻¹ * sigma^[r] b = (n.val)⁻¹) :
    Disjoint (LangCarrierGeometryR11.lower sigma r hr LP hLP n b hLang)
      (torus sigma r hr T0 hT) := by
  apply Subgroup.disjoint_def.mpr
  intro z hz hzT
  obtain ⟨l, rfl⟩ := hz
  obtain ⟨t, ht⟩ := hzT
  have he : (t : X) = b * l.val * b⁻¹ :=
    congrArg (fun x : LangCarrierGeometryR11.Ambient sigma r hr => x.left.val) ht
  have htfix : b * (t : X) * b⁻¹ = t :=
    mul_inv_eq_iff_eq_mul.mpr (hcentral ⟨b, hb⟩ t).eq
  have hlt : l.val = t := by
    apply (MulAut.conj b).injective
    exact he.symm.trans htfix.symm
  have hlT : l.val ∈ T0 := by rw [hlt]; exact t.property
  have hl1 : l = 1 := Subtype.ext (Subgroup.disjoint_def.mp hbase l.property hlT)
  rw [hl1, map_one]

/-- The exact finite torus gate in the same fixed-point coordinates. -/
theorem original_gate
    (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range = ⊤) :
    E7DiagonalE6DerivedR44.derived sigma r hr ⊔ torus sigma r hr T0 hT =
      LangCarrierGeometryR11.normal sigma r hr := by
  change (commutator (fixed sigma r)).map SemidirectProduct.inl ⊔
      (SemidirectProduct.inl.comp (Subgroup.inclusion hT)).range = _
  rw [MonoidHom.range_comp, ← Subgroup.map_sup, hgate, ← MonoidHom.range_eq_map]
  exact SemidirectProduct.range_inl_eq_ker_rightHom

end Feit.E7DiagonalConjugateTorusR44
