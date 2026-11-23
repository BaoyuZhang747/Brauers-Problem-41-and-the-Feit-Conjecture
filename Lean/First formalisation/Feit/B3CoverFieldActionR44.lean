import Feit.B3PairedStabilizerR44

/-! The actual covering ambient in the unitary B3 proof. A normal Spin
subgroup and one literal field lift generate E; their actual conjugation
square derives the full inner-field image on N. The retained B3 stabilizer
theorem then identifies this image with Aut(N)_rho. No action-image or
stabilizer equality is supplied. The original structural normal form and
same-character diagonal exclusion remain explicit source dependencies. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3CoverFieldActionR44
open CyclicAutomorphismAmbient

variable {N E : Type*} [Group N] [Fintype N] [Group E]
    (L : Subgroup E) [L.Normal] (spin : N ≃* L)

def action : E →* MulAut N :=
  (MulAut.congr spin.symm).toMonoidHom.comp (conjugationAction L)

theorem action_normal (n : N) : action L spin (spin n : E) = MulAut.conj n := by
  apply MulEquiv.ext
  intro x
  change spin.symm (spin n * spin x * (spin n)⁻¹) = n * x * n⁻¹
  simp only [map_mul,map_inv,spin.symm_apply_apply]

theorem normal_image : L.map (action L spin) = (MulAut.conj : N →* MulAut N).range := by
  apply le_antisymm
  · rintro a ⟨x,hx,rfl⟩
    refine ⟨spin.symm ⟨x,hx⟩, ?_⟩
    have h := action_normal L spin (spin.symm ⟨x,hx⟩)
    simpa only [spin.apply_symm_apply] using h.symm
  · rintro a ⟨n,rfl⟩
    exact ⟨spin n,(spin n).property,action_normal L spin n⟩

theorem action_generator (a : E) (phi : MulAut N)
    (hphi : ∀ n, (spin (phi n) : E) = a * (spin n : E) * a⁻¹) :
    action L spin a = phi := by
  apply MulEquiv.ext
  intro n
  have h : conjugationAction L a (spin n) = spin (phi n) := by
    apply Subtype.ext
    exact (hphi n).symm
  change spin.symm (conjugationAction L a (spin n)) = phi n
  rw [h,spin.symm_apply_apply]

theorem action_range (a : E) (phi : MulAut N)
    (hgenerate : L ⊔ Subgroup.zpowers a = ⊤)
    (hphi : ∀ n, (spin (phi n) : E) = a * (spin n : E) * a⁻¹) :
    (action L spin).range =
      (MulAut.conj : N →* MulAut N).range ⊔ Subgroup.zpowers phi := by
  rw [MonoidHom.range_eq_map, ← hgenerate, Subgroup.map_sup,
    normal_image, MonoidHom.map_zpowers, action_generator L spin a phi hphi]

theorem standard_action_range (phi : MulAut N) :
    (CyclicLiftSourceTransportR14.action phi).range =
      (MulAut.conj : N →* MulAut N).range ⊔ Subgroup.zpowers phi := by
  apply le_antisymm
  · rintro alpha ⟨a,rfl⟩
    have he : CyclicLiftSourceTransportR14.action phi a = MulAut.conj a.left * a.right.val := by
      apply MulEquiv.ext
      intro x
      exact CyclicLiftSourceTransportR14.action_apply phi a x
    rw [he]
    exact Subgroup.mul_mem_sup ⟨a.left,rfl⟩ a.right.property
  · apply sup_le
    · rintro alpha ⟨n,rfl⟩
      exact ⟨SemidirectProduct.inl n,CyclicLiftSourceTransportR14.action_inl phi n⟩
    · apply Subgroup.zpowers_le.mpr
      refine ⟨⟨1,⟨phi,Subgroup.mem_zpowers phi⟩⟩, ?_⟩
      apply MulEquiv.ext
      intro x
      simpa only [one_mul,inv_one,mul_one] using
        CyclicLiftSourceTransportR14.action_apply phi ⟨1,⟨phi,Subgroup.mem_zpowers phi⟩⟩ x

theorem full_action_image (a : E) (phi delta : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hgenerate : L ⊔ Subgroup.zpowers a = ⊤)
    (hphi : ∀ n, (spin (phi n) : E) = a * (spin n : E) * a⁻¹)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ n, rho.character (phi n) = rho.character n)
    (hdiagonal : ¬ ∀ n, rho.character (delta n) = rho.character n) :
    (conjugationImage L).map (MulAut.congr spin.symm).toMonoidHom =
      characterStabilizer (Irr.ofOrdinary rho) := by
  rw [← MonoidHom.range_comp]
  change (action L spin).range = _
  rw [action_range L spin a phi hgenerate hphi, ← standard_action_range phi]
  exact (B3PairedStabilizerR44.stabilizer_eq_action_range
    phi delta (Irr.ofOrdinary rho) hform hfield hdiagonal).symm

end Feit.B3CoverFieldActionR44
