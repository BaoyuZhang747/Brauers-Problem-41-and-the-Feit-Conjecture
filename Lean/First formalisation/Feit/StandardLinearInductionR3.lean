import Feit.LinearStaircaseInductionR3
import Feit.InductionTransport

/-! Literal centered-string induction in one standard general linear group.
The image subgroups, theta and eta are constructed by matrix reindexing. The
normalized function is proved to be the trace of an actual induced
representation. No algebraic GGGR or wavefront identification is assumed. -/

noncomputable section
namespace Feit.StandardLinearInductionR3
open CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (K : Type*) [Field K]
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (n : ℕ) (hsize : ∑ s, lengths s = n)

abbrev generalLinear := (Matrix (Fin n) (Fin n) K)ˣ

def indexEquiv : Index lengths ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hsize)

def ambientEquiv : LinearStaircaseInductionR3.generalLinear K lengths ≃*
    generalLinear K n :=
  Units.mapEquiv (Matrix.reindexRingEquiv K (indexEquiv lengths n hsize)).toMulEquiv

theorem ambientEquiv_entry (g : LinearStaircaseInductionR3.generalLinear K lengths)
    (i j : Index lengths) :
    (ambientEquiv K lengths n hsize g).val
      (indexEquiv lengths n hsize i) (indexEquiv lengths n hsize j) = g.val i j := by
  simp [ambientEquiv, Matrix.reindexRingEquiv, Matrix.reindex_apply]

def inclusion : upper K lengths →* generalLinear K n :=
  (ambientEquiv K lengths n hsize).toMonoidHom.comp (upper K lengths).subtype

theorem inclusion_injective : Function.Injective (inclusion K lengths n hsize) :=
  (ambientEquiv K lengths n hsize).injective.comp Subtype.val_injective

abbrev upperImage : Subgroup (generalLinear K n) := (inclusion K lengths n hsize).range

def upperEquiv : upper K lengths ≃* upperImage K lengths n hsize :=
  EmbeddedHeisenbergInductionR3.upperEquiv (inclusion K lengths n hsize)
    (inclusion_injective K lengths n hsize)

def normalImage : Subgroup (generalLinear K n) :=
  EmbeddedHeisenbergInductionR3.ambientNormal (inclusion K lengths n hsize)
    (inclusion_injective K lengths n hsize) (normal K lengths)

theorem normalImage_eq : normalImage K lengths n hsize =
    (normal K lengths).map (inclusion K lengths n hsize) :=
  EmbeddedHeisenbergInductionR3.ambientNormal_eq _ _ _

def normalEquiv : normal K lengths ≃* normalImage K lengths n hsize :=
  EmbeddedHeisenbergInductionR3.ambientEquiv (inclusion K lengths n hsize)
    (inclusion_injective K lengths n hsize) (normal K lengths)

@[simp] theorem upperEquiv_val (u : upper K lengths) :
    (upperEquiv K lengths n hsize u : generalLinear K n) = inclusion K lengths n hsize u := rfl

@[simp] theorem normalEquiv_val (u : normal K lengths) :
    (normalEquiv K lengths n hsize u : generalLinear K n) = inclusion K lengths n hsize u := rfl

theorem upperImage_mem (g : LinearStaircaseInductionR3.generalLinear K lengths) :
    ambientEquiv K lengths n hsize g ∈ upperImage K lengths n hsize ↔ g ∈ upper K lengths := by
  constructor
  · rintro ⟨u, hu⟩
    exact (ambientEquiv K lengths n hsize).injective hu ▸ u.property
  · intro hg
    exact ⟨⟨g, hg⟩, rfl⟩

variable [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def inducingEta : Irr (upperImage K lengths n hsize) :=
  VirtualFiberProduct.pullbackIrr (upperEquiv K lengths n hsize).symm (eta K lengths p)

def inducingTheta : normalImage K lengths n hsize →* ℂˣ :=
  EmbeddedHeisenbergInductionR3.ambientTheta (inclusion K lengths n hsize)
    (inclusion_injective K lengths n hsize) (normal K lengths) (theta K lengths p)

@[simp] theorem inducingEta_original (u : upper K lengths) :
    inducingEta K lengths n hsize p (upperEquiv K lengths n hsize u) = eta K lengths p u := by
  rw [inducingEta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

@[simp] theorem inducingTheta_original (u : normal K lengths) :
    inducingTheta K lengths n hsize p (normalEquiv K lengths n hsize u) = theta K lengths p u :=
  EmbeddedHeisenbergInductionR3.ambientTheta_original _ _ _ _ _

theorem inducingEta_degree : (inducingEta K lengths n hsize p).degree =
    Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) :=
  (VirtualFiberProduct.pullbackIrr_degree _ _).trans (eta_degree K lengths p)

theorem inducingEta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (inducingEta K lengths n hsize p).field = cyclotomicField p :=
  (VirtualCentralizer.pullbackIrr_field _ _).trans (eta_field K lengths p hsupport)

def induced : generalLinear K n → ℂ :=
  inducedCharacterFunction (upperImage K lengths n hsize) (inducingEta K lengths n hsize p)

theorem induced_normalized (g : generalLinear K n) :
    induced K lengths n hsize p g =
      (Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (normalImage K lengths n hsize)
          (fun u => (inducingTheta K lengths n hsize p u : ℂ)) g := by
  have h := EmbeddedHeisenbergInductionR3.induced (inclusion K lengths n hsize)
    (inclusion_injective K lengths n hsize) (normal K lengths) (theta K lengths p)
    (theta_invariant K lengths p) (commutator_mem_normal K lengths) (theta_radical K lengths p) g
  change induced K lengths n hsize p g = ((eta K lengths p).degree : ℂ)⁻¹ *
    inducedCharacterFunction (normalImage K lengths n hsize)
      (fun u => (inducingTheta K lengths n hsize p u : ℂ)) g at h
  simpa only [eta_degree, Nat.cast_pow] using h

theorem induced_transport (g : LinearStaircaseInductionR3.generalLinear K lengths) :
    induced K lengths n hsize p (ambientEquiv K lengths n hsize g) =
      inducedCharacterFunction (upper K lengths) (eta K lengths p) g := by
  have h := InductionTransport.induced (ambientEquiv K lengths n hsize) (upper K lengths)
    (upperImage K lengths n hsize) (upperImage_mem K lengths n hsize)
    (inducingEta K lengths n hsize p) g
  have he : (fun t => inducingEta K lengths n hsize p
      (InductionTransport.subgroupEquiv (ambientEquiv K lengths n hsize) (upper K lengths)
        (upperImage K lengths n hsize) (upperImage_mem K lengths n hsize) t)) =
      (eta K lengths p : upper K lengths → ℂ) := by
    funext t
    exact inducingEta_original K lengths n hsize p t
  rw [he] at h
  exact h.symm

local instance : Fintype (generalLinear K n) := Fintype.ofFinite _

abbrev inducedRepresentation :=
  finiteInducedRepresentation (upperImage K lengths n hsize)
    (inducingEta K lengths n hsize p).realization.representation

theorem inducedRepresentation_character :
    (inducedRepresentation K lengths n hsize p).character = induced K lengths n hsize p := by
  rw [inducedRepresentation, finiteInducedRepresentation_character]
  change inducedCharacterFunction _ (inducingEta K lengths n hsize p).realization.character = _
  rw [Irr.realization_character]
  rfl

theorem inducedRepresentation_normalized :
    (inducedRepresentation K lengths n hsize p).character =
      fun g => (Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (normalImage K lengths n hsize)
          (fun u => (inducingTheta K lengths n hsize p u : ℂ)) g := by
  rw [inducedRepresentation_character]
  exact funext (induced_normalized K lengths n hsize p)

end Feit.StandardLinearInductionR3
