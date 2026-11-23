import Feit.G2OriginalPrincipalInterfacesR28
import Feit.CyclicLiftSourceTransportR14

/-! The original cyclic ambient acts through precisely the cited pinned
automorphism dictionary. Trivial centralizer and the full transported action
image are deductions from that dictionary, not extra geometry assumptions. -/
noncomputable section
namespace Feit.G2OriginalFaithfulAmbientR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

theorem equivalence_inr (t : Subgroup.zpowers phi) :
    A.equivalence (SemidirectProduct.inr t) = t.val := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp t.property
  have ht : t = generatorAut phi ^ z := Subtype.ext hz.symm
  rw [ht, map_zpow]
  change A.equivalence (generatorElement phi ^ z) = phi ^ z
  rw [map_zpow, A.generator_value]

theorem action_eq : CyclicLiftSourceTransportR14.action phi = A.equivalence.toMonoidHom := by
  apply MonoidHom.ext
  intro a
  change CyclicLiftSourceTransportR14.action phi a = A.equivalence a
  calc
    CyclicLiftSourceTransportR14.action phi a = MulAut.conj a.left * a.right.val := by
      apply MulEquiv.ext
      intro x
      exact CyclicLiftSourceTransportR14.action_apply phi a x
    _ = A.equivalence (SemidirectProduct.inl a.left * SemidirectProduct.inr a.right) := by
      rw [map_mul, A.normal_value, equivalence_inr sigma f hr A]
    _ = A.equivalence a := congrArg A.equivalence (SemidirectProduct.inl_left_mul_inr_right a)

include A in
theorem centralizer_eq_bot :
    Subgroup.centralizer (normal phi : Set (Ambient phi)) = ⊥ := by
  rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
  intro x y h
  apply A.equivalence.injective
  change A.equivalence.toMonoidHom x = A.equivalence.toMonoidHom y
  rw [← action_eq sigma f hr A]
  exact congrArg (MulAut.congr (normalEquiv phi).symm) h

include A in
theorem action_image :
    (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom = ⊤ := by
  rw [← MonoidHom.range_comp]
  change (CyclicLiftSourceTransportR14.action phi).range = ⊤
  rw [action_eq sigma f hr A]
  exact MonoidHom.range_eq_top.mpr A.equivalence.surjective

end Feit.G2OriginalFaithfulAmbientR28
