import Feit.HeckeCommutantAmbientRangeR25
import Feit.LinearRangeRepresentationTransportR23

/-! Transport the prescribed commutant component through an actual ambient
representation equivalence. Its image is the literal normal isotypic component.
This parameterizes the accepted original induction proof without split root
coordinates; it introduces no group, character, or isotypic-image hypothesis. -/
noncomputable section
namespace Feit.CommutantAmbientImageR28
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeCommutantIsotypicTransportR25

variable {G V W H : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V) (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (psi : MulAut G) (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)
  (T : Representation ℂ (Ambient psi) W)
  (j : Representation.Equiv T (representation psi rho C hcov hpow))

local notation "NormalT" => MonoidHom.comp T (SemidirectProduct.inl : G →* Ambient psi)

def normalInverse : IntertwiningMap rho (NormalT) where
  toLinearMap := j.symm.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    have h := IntertwiningMap.isIntertwining (representation psi rho C hcov hpow) T
      j.symm.toIntertwiningMap (SemidirectProduct.inl g) x
    rw [representation_inl] at h
    exact h

variable (e : H) (he : IsIdempotentElem e)
local notation "Comp" => componentExtension rho Phi C hcomm psi hcov hpow e he

def componentMap : IntertwiningMap (Comp) T :=
  j.symm.toIntertwiningMap.comp
    (HeckeCommutantAmbientRangeR25.inclusion rho Phi C hcomm psi hcov hpow e he)

local notation "q" => componentMap rho Phi C hcomm psi hcov hpow T j e he

theorem componentMap_apply (x : LinearMap.range (Phi e).toLinearMap) :
    (q) x = j.symm (x : V) := rfl

theorem componentMap_injective : Function.Injective (q) :=
  j.symm.injective.comp Subtype.val_injective

def image : Subrepresentation T := (q).range

local notation "Image" => image rho Phi C hcomm psi hcov hpow T j e he

def componentEquiv : Representation.Equiv (Comp) (Image).toRepresentation :=
  Representation.Equiv.mk
    (LinearEquiv.ofInjective (q).toLinearMap
      (componentMap_injective rho Phi C hcomm psi hcov hpow T j e he))
    (fun a => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact IntertwiningMap.isIntertwining (Comp) T (q) a x)

theorem componentEquiv_value (x : LinearMap.range (Phi e).toLinearMap) :
    (componentEquiv rho Phi C hcomm psi hcov hpow T j e he x : W) =
      j.symm (x : V) := rfl

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (tau : Representation ℂ G U)

theorem range_eq_projector
    (hprojector : Phi e = IsotypicCharacterProjectorR2.intertwiner tau rho) :
    (Image).toSubmodule = LinearMap.range
      (IsotypicCharacterProjectorR2.operator tau (NormalT)) := by
  have hn := IsotypicCharacterProjectorR2.operator_natural tau rho (NormalT)
    (normalInverse rho C psi hcov hpow T j)
  have hvalue (v : V) : Phi e v = IsotypicCharacterProjectorR2.operator tau rho v :=
    congrArg (fun a : IntertwiningMap rho rho => a v) hprojector
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨y, hy⟩ := v.property
    refine ⟨j.symm y, ?_⟩
    have h := LinearMap.congr_fun hn y
    change IsotypicCharacterProjectorR2.operator tau (NormalT) (j.symm y) =
      j.symm (IsotypicCharacterProjectorR2.operator tau rho y) at h
    exact h.trans (congrArg j.symm ((hvalue y).symm.trans hy))
  · rintro ⟨y, rfl⟩
    refine ⟨⟨Phi e (j y), ⟨j y, rfl⟩⟩, ?_⟩
    have h := LinearMap.congr_fun hn (j y)
    change IsotypicCharacterProjectorR2.operator tau (NormalT) (j.symm (j y)) =
      j.symm (IsotypicCharacterProjectorR2.operator tau rho (j y)) at h
    rw [Representation.Equiv.symm_apply_apply] at h
    exact (congrArg j.symm (hvalue (j y))).trans h.symm

theorem mem_image_iff [IsIrreducible tau]
    (hprojector : Phi e = IsotypicCharacterProjectorR2.intertwiner tau rho) (x : W) :
    x ∈ (Image).toSubmodule ↔
      (Representation.asModuleEquiv (NormalT)).symm x ∈
        isotypicComponent (MonoidAlgebra ℂ G) (Representation.asModule (NormalT))
          tau.asModule := by
  letI : FiniteDimensional ℂ W := Module.Finite.of_injective j.toLinearMap j.injective
  rw [range_eq_projector rho Phi C hcomm psi hcov hpow T j e he tau hprojector]
  rw [← IsotypicCharacterProjectorR2.range_moduleOperator tau (NormalT)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(Representation.asModuleEquiv (NormalT)).symm y, ?_⟩
    apply (Representation.asModuleEquiv (NormalT)).injective
    exact hy
  · rintro ⟨y, hy⟩
    refine ⟨(Representation.asModuleEquiv (NormalT)) y, ?_⟩
    exact congrArg (Representation.asModuleEquiv (NormalT)) hy

theorem image_character (a : Ambient psi) :
    Representation.character (k := ℂ) (V := (Image).toSubmodule)
      (Image).toRepresentation a =
      Representation.character (k := ℂ) (V := LinearMap.range (Phi e).toLinearMap)
        (Comp) a :=
  (congrFun (Representation.char_iso
    (componentEquiv rho Phi C hcomm psi hcov hpow T j e he)) a).symm

end Feit.CommutantAmbientImageR28
