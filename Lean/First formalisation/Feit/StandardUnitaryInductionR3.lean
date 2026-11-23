import Feit.CenteredStandardUnitaryGroupR3
import Feit.UnitaryStaircaseInductionR3
import Feit.InductionTransport

/-! The literal induced character for any finite string family in the same
identity-Gram unitary group on Fin n. The signed form isometry is constructed,
not supplied. Both subgroups and characters are transported by its actual
inclusion. This is an induced family; no identification with a named GGGR or
wavefront family is asserted here. Repeated and empty string families are allowed. -/

noncomputable section
namespace Feit.StandardUnitaryInductionR3
open CenteredStandardUnitaryGroupR3 HermitianIsometryGroupEquivR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3 CenteredUnitaryDegreeFieldR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (n : ℕ) (hsize : ∑ s, lengths s = n)

instance ambient_finite : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

/-- The constructed change of Hermitian form and coordinate reindexing. -/
def ambientEquiv : UnitaryStaircaseInductionR3.GU F K hquad lengths ≃*
    standardGU F K hquad n :=
  (standardUnitaryEquiv F K hquad lengths).trans
    (standardReindexEquiv (finCongr hsize)
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv)

/-- The actual U1 inclusion in the common standard ambient group. -/
def inclusion : upper F K hquad lengths →* standardGU F K hquad n :=
  (ambientEquiv F K hquad lengths n hsize).toMonoidHom.comp
    (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths)

theorem inclusion_injective : Function.Injective (inclusion F K hquad lengths n hsize) :=
  (ambientEquiv F K hquad lengths n hsize).injective.comp
    (UnitaryStaircaseInductionR3.guInclusion_injective F K hquad lengths)

abbrev upperImage : Subgroup (standardGU F K hquad n) :=
  (inclusion F K hquad lengths n hsize).range

def upperEquiv : upper F K hquad lengths ≃* upperImage F K hquad lengths n hsize :=
  EmbeddedHeisenbergInductionR3.upperEquiv (inclusion F K hquad lengths n hsize)
    (inclusion_injective F K hquad lengths n hsize)

def normalImage : Subgroup (standardGU F K hquad n) :=
  EmbeddedHeisenbergInductionR3.ambientNormal (inclusion F K hquad lengths n hsize)
    (inclusion_injective F K hquad lengths n hsize) (normal F K hquad lengths)

theorem normalImage_eq : normalImage F K hquad lengths n hsize =
    (normal F K hquad lengths).map (inclusion F K hquad lengths n hsize) :=
  EmbeddedHeisenbergInductionR3.ambientNormal_eq _ _ _

def normalEquiv : normal F K hquad lengths ≃* normalImage F K hquad lengths n hsize :=
  EmbeddedHeisenbergInductionR3.ambientEquiv (inclusion F K hquad lengths n hsize)
    (inclusion_injective F K hquad lengths n hsize) (normal F K hquad lengths)

@[simp] theorem upperEquiv_val (u : upper F K hquad lengths) :
    (upperEquiv F K hquad lengths n hsize u : standardGU F K hquad n) =
      inclusion F K hquad lengths n hsize u := rfl

@[simp] theorem normalEquiv_val (u : normal F K hquad lengths) :
    (normalEquiv F K hquad lengths n hsize u : standardGU F K hquad n) =
      inclusion F K hquad lengths n hsize u := rfl

theorem upperImage_mem (g : UnitaryStaircaseInductionR3.GU F K hquad lengths) :
    ambientEquiv F K hquad lengths n hsize g ∈ upperImage F K hquad lengths n hsize ↔
      g ∈ UnitaryStaircaseInductionR3.guUpper F K hquad lengths := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (ambientEquiv F K hquad lengths n hsize).injective hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def inducingEta : Irr (upperImage F K hquad lengths n hsize) :=
  VirtualFiberProduct.pullbackIrr (upperEquiv F K hquad lengths n hsize).symm
    (eta F K hquad lengths p)

def inducingTheta : normalImage F K hquad lengths n hsize →* ℂˣ :=
  EmbeddedHeisenbergInductionR3.ambientTheta (inclusion F K hquad lengths n hsize)
    (inclusion_injective F K hquad lengths n hsize) (normal F K hquad lengths)
    (theta F K hquad lengths p)

@[simp] theorem inducingEta_original (u : upper F K hquad lengths) :
    inducingEta F K hquad lengths n hsize p (upperEquiv F K hquad lengths n hsize u) =
      eta F K hquad lengths p u := by
  rw [inducingEta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

@[simp] theorem inducingTheta_original (u : normal F K hquad lengths) :
    inducingTheta F K hquad lengths n hsize p (normalEquiv F K hquad lengths n hsize u) =
      theta F K hquad lengths p u :=
  EmbeddedHeisenbergInductionR3.ambientTheta_original _ _ _ _ _

theorem inducingEta_degree : (inducingEta F K hquad lengths n hsize p).degree =
    Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) :=
  (VirtualFiberProduct.pullbackIrr_degree _ _).trans (eta_degree F K hquad lengths p)

theorem inducingEta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (inducingEta F K hquad lengths n hsize p).field = cyclotomicField p :=
  (VirtualCentralizer.pullbackIrr_field _ _).trans (eta_field F K hquad lengths p hsupport)

/-- The literal induced function, without a representation-theoretic naming convention. -/
def induced : standardGU F K hquad n → ℂ :=
  inducedCharacterFunction (upperImage F K hquad lengths n hsize)
    (inducingEta F K hquad lengths n hsize p)

theorem induced_normalized (g : standardGU F K hquad n) :
    induced F K hquad lengths n hsize p g =
      (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (normalImage F K hquad lengths n hsize)
          (fun u => (inducingTheta F K hquad lengths n hsize p u : ℂ)) g := by
  have h := EmbeddedHeisenbergInductionR3.induced (inclusion F K hquad lengths n hsize)
    (inclusion_injective F K hquad lengths n hsize) (normal F K hquad lengths)
    (theta F K hquad lengths p) (theta_invariant F K hquad lengths p)
    (commutator_mem_normal F K hquad lengths) (theta_radical F K hquad lengths p) g
  change induced F K hquad lengths n hsize p g =
    ((eta F K hquad lengths p).degree : ℂ)⁻¹ *
      inducedCharacterFunction (normalImage F K hquad lengths n hsize)
        (fun u => (inducingTheta F K hquad lengths n hsize p u : ℂ)) g at h
  simpa only [eta_degree, Nat.cast_pow] using h

/-- The standard-ambient function is exactly the signed-form induced character
under the constructed isomorphism, not merely an abstract equal-degree model. -/
theorem induced_transport (g : UnitaryStaircaseInductionR3.GU F K hquad lengths) :
    induced F K hquad lengths n hsize p (ambientEquiv F K hquad lengths n hsize g) =
      inducedCharacterFunction (UnitaryStaircaseInductionR3.guUpper F K hquad lengths)
        (UnitaryStaircaseInductionR3.guEta F K hquad lengths p) g := by
  have h := InductionTransport.induced (ambientEquiv F K hquad lengths n hsize)
    (UnitaryStaircaseInductionR3.guUpper F K hquad lengths)
    (upperImage F K hquad lengths n hsize) (upperImage_mem F K hquad lengths n hsize)
    (inducingEta F K hquad lengths n hsize p) g
  have he : (fun t => inducingEta F K hquad lengths n hsize p
      (InductionTransport.subgroupEquiv (ambientEquiv F K hquad lengths n hsize)
        (UnitaryStaircaseInductionR3.guUpper F K hquad lengths)
        (upperImage F K hquad lengths n hsize) (upperImage_mem F K hquad lengths n hsize) t)) =
      (UnitaryStaircaseInductionR3.guEta F K hquad lengths p :
        UnitaryStaircaseInductionR3.guUpper F K hquad lengths → ℂ) := by
    funext t
    obtain ⟨u, rfl⟩ := (EmbeddedHeisenbergInductionR3.upperEquiv
      (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths)
      (UnitaryStaircaseInductionR3.guInclusion_injective F K hquad lengths)).surjective t
    change inducingEta F K hquad lengths n hsize p
      (upperEquiv F K hquad lengths n hsize u) = _
    rw [inducingEta_original]
    simp only [UnitaryStaircaseInductionR3.guEta, VirtualFiberProduct.pullbackIrr_apply,
      MulEquiv.symm_apply_apply]
  rw [he] at h
  exact h.symm

local instance : Fintype (standardGU F K hquad n) := Fintype.ofFinite _

/-- The actual finite-dimensional equivariant-function induced representation. -/
abbrev inducedRepresentation :=
  finiteInducedRepresentation (upperImage F K hquad lengths n hsize)
    (inducingEta F K hquad lengths n hsize p).realization.representation

theorem inducedRepresentation_character :
    (inducedRepresentation F K hquad lengths n hsize p).character =
      induced F K hquad lengths n hsize p := by
  rw [inducedRepresentation, finiteInducedRepresentation_character]
  change inducedCharacterFunction _ (inducingEta F K hquad lengths n hsize p).realization.character = _
  rw [Irr.realization_character]
  rfl

theorem inducedRepresentation_normalized :
    (inducedRepresentation F K hquad lengths n hsize p).character =
      fun g => (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (normalImage F K hquad lengths n hsize)
          (fun u => (inducingTheta F K hquad lengths n hsize p u : ℂ)) g := by
  rw [inducedRepresentation_character]
  exact funext (induced_normalized F K hquad lengths n hsize p)

end Feit.StandardUnitaryInductionR3
