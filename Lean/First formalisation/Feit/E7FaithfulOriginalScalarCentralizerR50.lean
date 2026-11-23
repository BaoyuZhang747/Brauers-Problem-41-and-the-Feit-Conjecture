import Feit.OuterActions

/-! The faithful E7 regular-cover scalar centralizer, on the original groups.
The projective quotient, its scalar kernel and its image of the simply
connected subgroup are supplied by the precise regular-embedding dictionary.
Faithfulness is that of the published natural adjoint-by-field action.
The full centralizer and its inverse scalar coordinate are derived here.
Scalar elements need only centralize the normal subgroup, not the whole
field semidirect product. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7FaithfulOriginalScalarCentralizerR50

variable {A B C : Type*} [Group A] [Group B] [Group C]
  (q : A →* B) (M : Subgroup A) (S : Subgroup B) [S.Normal]
  (himage : M.map q=S)
  (hfaithful : Function.Injective (conjugationAction S))
  (j : C →* A) (hj : Function.Injective j)
  (hker : q.ker=j.range)
  (hcomm : ∀ c n, n∈M → Commute (j c) n)

include himage hfaithful in
theorem original_centralizer_le_kernel :
    Subgroup.centralizer (M : Set A) ≤ q.ker := by
  intro a ha
  have hqa : q a ∈ Subgroup.centralizer (S : Set B) := by
    intro s hs
    rw [←himage] at hs
    obtain ⟨n,hn,rfl⟩ := hs
    change q n*q a=q a*q n
    rw [←map_mul,←map_mul,ha n hn]
  rw [←conjugationAction_ker] at hqa
  change conjugationAction S (q a)=1 at hqa
  change q a=1
  apply hfaithful
  simpa only [map_one] using hqa

include himage hfaithful hker hcomm in
theorem original_centralizer :
    Subgroup.centralizer (M : Set A)=j.range := by
  apply le_antisymm
  · rw [←hker]
    exact original_centralizer_le_kernel q M S himage hfaithful
  · rintro a ⟨c,rfl⟩ n hn
    exact (hcomm c n hn).eq.symm

def scalarEquiv : C ≃* Subgroup.centralizer (M : Set A) :=
  (MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr
    (original_centralizer q M S himage hfaithful j hker hcomm).symm)

theorem scalarEquiv_val (c : C) :
    (scalarEquiv q M S himage hfaithful j hj hker hcomm c : A)=j c := rfl

def scalar : Subgroup.centralizer (M : Set A) →* C :=
  (scalarEquiv q M S himage hfaithful j hj hker hcomm).symm.toMonoidHom

theorem original_scalar (z : Subgroup.centralizer (M : Set A)) :
    j (scalar q M S himage hfaithful j hj hker hcomm z)=(z : A) := by
  exact congrArg Subtype.val
    ((scalarEquiv q M S himage hfaithful j hj hker hcomm).apply_symm_apply z)

variable {H : Type*} [Group H] (i : H →* A) (k : C →* H)
  (hji : j=i.comp k)

def centralRegular : Subgroup.centralizer (M : Set A) →* H :=
  k.comp (scalar q M S himage hfaithful j hj hker hcomm)

include hji in
theorem original_central_in (z : Subgroup.centralizer (M : Set A)) :
    i (centralRegular q M S himage hfaithful j hj hker hcomm k z)=(z : A) := by
  change (i.comp k) (scalar q M S himage hfaithful j hj hker hcomm z)=_
  rw [←hji]
  exact original_scalar q M S himage hfaithful j hj hker hcomm z

#check original_centralizer_le_kernel
#check original_centralizer
#check scalarEquiv
#check scalarEquiv_val
#check scalar
#check original_scalar
#check centralRegular
#check original_central_in
end Feit.E7FaithfulOriginalScalarCentralizerR50
