import Feit.NumberFieldModularSystem
import Mathlib.RingTheory.Ideal.Pointwise

/-!
Prime-stabilizing number-field automorphisms act on the actual localized ring
of integers and its residue field. Both coefficient squares commute. The
usual ideal inertia subgroup acts trivially on that residue field; this is
proved from its defining congruences on the ring of integers.
-/

noncomputable section
namespace Feit.NumberFieldModularSystem

open NumberField
open scoped Pointwise

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
  (P : Ideal (𝓞 F)) [P.IsPrime]

abbrev decompositionGroup := MulAction.stabilizer (F ≃ₐ[K] F) P

def integralAut (σ : decompositionGroup K F P) : (𝓞 F) ≃+* (𝓞 F) :=
  MulSemiringAction.toRingAut (F ≃ₐ[K] F) (𝓞 F) σ.val

omit [P.IsPrime] in
theorem integralAut_mem_iff (σ : decompositionGroup K F P) (x : 𝓞 F) :
    integralAut K F P σ x ∈ P ↔ x ∈ P := by
  have hs : σ.val • P = P := σ.property
  simpa only [integralAut, MulSemiringAction.toRingAut_apply,
    MulSemiringAction.toRingEquiv_apply_apply, hs] using
    (Ideal.smul_mem_pointwise_smul_iff (a := σ.val) (S := P) (x := x))

omit [P.IsPrime] in
theorem integralAut_comap (σ : decompositionGroup K F P) :
    P = P.comap (integralAut K F P σ).toRingHom := by
  ext x
  exact (integralAut_mem_iff K F P σ x).symm

def localAut (σ : decompositionGroup K F P) : localRing F P ≃+* localRing F P :=
  Localization.localRingEquiv P P (integralAut K F P σ) (integralAut_comap K F P σ)

@[simp] theorem localAut_integral (σ : decompositionGroup K F P) (x : 𝓞 F) :
    localAut K F P σ (algebraMap (𝓞 F) (localRing F P) x) =
      algebraMap (𝓞 F) (localRing F P) (integralAut K F P σ x) :=
  Localization.localRingHom_to_map P P (integralAut K F P σ).toRingHom
    (integralAut_comap K F P σ) x

def residueAut (σ : decompositionGroup K F P) : residueField F P ≃+* residueField F P :=
  IsLocalRing.ResidueField.mapEquiv (localAut K F P σ)

theorem residue_compatible (σ : decompositionGroup K F P) (r : localRing F P) :
    residueAut K F P σ (algebraMap (localRing F P) (residueField F P) r) =
      algebraMap (localRing F P) (residueField F P) (localAut K F P σ r) := rfl

variable [NumberField F]

theorem fraction_compatible (σ : decompositionGroup K F P) (r : localRing F P) :
    σ.val (algebraMap (localRing F P) F r) =
      algebraMap (localRing F P) F (localAut K F P σ r) := by
  have he : σ.val.toRingHom.comp (algebraMap (localRing F P) F) =
      (algebraMap (localRing F P) F).comp (localAut K F P σ).toRingHom := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    change σ.val (algebraMap (localRing F P) F
      (algebraMap (𝓞 F) (localRing F P) x)) =
      algebraMap (localRing F P) F
        (localAut K F P σ (algebraMap (𝓞 F) (localRing F P) x))
    rw [localAut_integral, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    rfl
  exact DFunLike.congr_fun he r

theorem integral_residue_surjective (hP : P ≠ ⊥) :
    Function.Surjective (algebraMap (𝓞 F) (residueField F P)) := by
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  intro x
  obtain ⟨y, hy⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal P (localRing F P)).surjective x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨r, hy⟩

/-- Membership in the actual ideal inertia group supplies identity residue
action, rather than a coefficient-compatibility assumption. -/
theorem residueAut_eq_one_of_inertia (hP : P ≠ ⊥) (σ : decompositionGroup K F P)
    (hσ : σ.val ∈ P.inertia (F ≃ₐ[K] F)) : residueAut K F P σ = 1 := by
  ext x
  obtain ⟨r, rfl⟩ := integral_residue_surjective F P hP x
  change residueAut K F P σ
    (algebraMap (localRing F P) (residueField F P)
      (algebraMap (𝓞 F) (localRing F P) r)) =
    algebraMap (localRing F P) (residueField F P)
      (algebraMap (𝓞 F) (localRing F P) r)
  rw [residue_compatible, localAut_integral]
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).2
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff (localRing F P) P _).2 (hσ r))

def inertiaToDecomposition : P.inertia (F ≃ₐ[K] F) →* decompositionGroup K F P :=
  Subgroup.inclusion (Ideal.inertia_le_stabilizer P)

theorem inertia_residue_compatible (hP : P ≠ ⊥) (σ : P.inertia (F ≃ₐ[K] F))
    (r : localRing F P) :
    algebraMap (localRing F P) (residueField F P) r =
      algebraMap (localRing F P) (residueField F P)
        (localAut K F P (inertiaToDecomposition K F P σ) r) := by
  have h := residue_compatible K F P (inertiaToDecomposition K F P σ) r
  rw [residueAut_eq_one_of_inertia K F P hP _ σ.property] at h
  exact h

end Feit.NumberFieldModularSystem
