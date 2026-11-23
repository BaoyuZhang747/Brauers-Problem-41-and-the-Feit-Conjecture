import Feit.G2OriginalFieldAmbientR28
import Feit.CentralInflationMatchedPairR11

/-! The literal pure outer complement for the scalar G2 cases. Its intersection,
factorisation and properness are proved from semidirect coordinates. The SAME
original automorphism order proves nontriviality of S, including f = 1. -/
noncomputable section
namespace Feit.G2OriginalScalarComplementR28
open CyclicAutomorphismAmbient EndomorphismFixedPeriodR11
open G2OriginalPrincipalInterfacesR28

section Complement
variable {T : Type*} [Group T] (psi : MulAut T)

def outer : Subgroup (Ambient psi) :=
  (SemidirectProduct.inr : Subgroup.zpowers psi →* Ambient psi).range

theorem normal_inf_outer : normal psi ⊓ outer psi = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨t, rfl⟩ := hx.2
  have ht : t = 1 := hx.1
  simp only [ht, map_one, Subgroup.one_mem]

theorem factor (x : Ambient psi) :
    ∃ n : normal psi, ∃ h : outer psi, x = (n : Ambient psi) * (h : Ambient psi) := by
  refine ⟨normalEquiv psi x.left, ⟨SemidirectProduct.inr x.right, ⟨x.right, rfl⟩⟩, ?_⟩
  exact (SemidirectProduct.inl_left_mul_inr_right x).symm

theorem normal_ne_bot [Nontrivial T] : normal psi ≠ ⊥ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : T)
  have hm : (SemidirectProduct.inl g : Ambient psi) ∈ normal psi :=
    (normalEquiv psi g).property
  rw [h, Subgroup.mem_bot] at hm
  apply hg
  exact SemidirectProduct.inl_injective (hm.trans (map_one SemidirectProduct.inl).symm)

theorem lower_proper [Nontrivial T] : normal psi ⊓ outer psi < normal psi := by
  rw [normal_inf_outer]
  exact bot_lt_iff_ne_bot.mpr (normal_ne_bot psi)

def geometry [Nontrivial T]
    (hc : Subgroup.centralizer (normal psi : Set (Ambient psi)) = ⊥) :
    MatchedPairGeometry (normal psi) (outer psi) where
  normal := inferInstance
  centralizer_le := by rw [hc]; exact bot_le
  factor := factor psi
  lower_proper := lower_proper psi

end Complement

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f hr)

include A in
theorem original_nontrivial : Nontrivial (fixed sigma (2 * f)) := by
  classical
  by_contra hn
  letI : Subsingleton (fixed sigma (2 * f)) := not_nontrivial_iff_subsingleton.mp hn
  have hp : automorphism sigma (2 * f) hr = 1 := by
    apply MulEquiv.ext
    intro g
    exact Subsingleton.elim _ _
  have ho := A.order
  rw [hp, orderOf_one] at ho
  omega

def equal_geometry : MatchedPairGeometry
    (normal (automorphism sigma (2 * f) hr)) (outer (automorphism sigma (2 * f) hr)) := by
  letI := original_nontrivial sigma f hr A
  exact geometry _ (G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A)

def mixed_geometry : MatchedPairGeometry
    (normal (automorphism sigma (2 * f) hr ^ 2))
    (outer (automorphism sigma (2 * f) hr ^ 2)) := by
  letI := original_nontrivial sigma f hr A
  exact geometry _ (G2OriginalFieldAmbientR28.centralizer_eq_bot sigma f hr A)

end Feit.G2OriginalScalarComplementR28
