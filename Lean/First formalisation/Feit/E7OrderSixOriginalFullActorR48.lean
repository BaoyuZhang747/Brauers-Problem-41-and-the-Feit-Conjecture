import Feit.B3CoverFieldActionR44

/-! The original regular/field ambient with actual field and diagonal lifts
induces every automorphism in the structural inner-field-diagonal normal
form. The SAME ordinary extension identifies this action image with the
full character stabilizer. No action-image or stabilizer equality is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalFullActorR48
open CyclicAutomorphismAmbient B3CoverFieldActionR44

variable {N A : Type*} [Group N] [Fintype N] [Group A] [Finite A]
  (L : Subgroup A) [L.Normal] (spin : N ≃* L)
  (phi delta : MulAut N)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
  (fieldLift diagonalLift : A)
  (hfield : ∀ n : N, (spin (phi n) : A)=fieldLift*(spin n : A)*fieldLift⁻¹)
  (hdiagonal : ∀ n : N, (spin (delta n) : A)=diagonalLift*(spin n : A)*diagonalLift⁻¹)

include hform hfield hdiagonal in
theorem original_action_top :
    (conjugationImage L).map (MulAut.congr spin.symm).toMonoidHom=⊤ := by
  rw [← MonoidHom.range_comp]
  change (action L spin).range=⊤
  apply top_unique
  intro alpha _
  have hinner (n : N) : MulAut.conj n ∈ (action L spin).range :=
    ⟨spin n,action_normal L spin n⟩
  have hphi : phi ∈ (action L spin).range :=
    ⟨fieldLift,action_generator L spin fieldLift phi hfield⟩
  have hdelta : delta ∈ (action L spin).range :=
    ⟨diagonalLift,action_generator L spin diagonalLift delta hdiagonal⟩
  have hpow : Subgroup.zpowers phi ≤ (action L spin).range := Subgroup.zpowers_le.mpr hphi
  obtain ⟨n,q,h | h⟩ := hform alpha
  · rw [h]
    exact (action L spin).range.mul_mem (hinner n) (hpow q.property)
  · rw [h]
    exact (action L spin).range.mul_mem
      ((action L spin).range.mul_mem (hinner n) (hpow q.property)) hdelta

include hform hfield hdiagonal in
theorem original_full_stabilizer (rho : OrdinaryIrreducibleCharacter N)
    (R : OrdinaryIrreducibleCharacter A)
    (hR : ∀ n : N, R.character (spin n : A)=rho.character n) :
    (conjugationImage L).map (MulAut.congr spin.symm).toMonoidHom=
      characterStabilizer (Irr.ofOrdinary rho) := by
  have htop := original_action_top L spin phi delta hform fieldLift diagonalLift hfield hdiagonal
  apply le_antisymm
  · rw [← MonoidHom.range_comp]
    change (action L spin).range ≤ _
    rintro alpha ⟨g,rfl⟩ n
    change rho.character (action L spin g n)=rho.character n
    have hs : (spin (action L spin g n) : A)=g*(spin n : A)*g⁻¹ := by
      change ((spin (spin.symm (conjugationAction L g (spin n)))) : A)=_
      rw [spin.apply_symm_apply]
      rfl
    calc
      _ = R.character (spin (action L spin g n) : A) := (hR _).symm
      _ = R.character (g*(spin n : A)*g⁻¹) := by rw [hs]
      _ = R.character (spin n : A) := R.representation.char_conj (spin n : A) g
      _ = rho.character n := hR n
  · rw [htop]
    exact le_top

end Feit.E7OrderSixOriginalFullActorR48
