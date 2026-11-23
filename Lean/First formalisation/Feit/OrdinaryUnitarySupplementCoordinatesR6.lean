import Feit.OrdinarySelectorSupplementTransportR6
import Feit.OrdinaryUniformBetaCoordinatesR6
import Feit.OrdinaryUnequalSelectorCoordinatesR6
import Feit.OrdinaryUnitaryDatumCoordinatesR6

/-! Actual pair and full-supplement transport to the same canonical SU
coordinates used by the source field computations. The subgroup equivalence
has a literal ambient inclusion square and preserves the original eta.
The unequal family uses its own full row lengths, without a uniform alias.
No character, field, multiplicity or supplement comparison is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnitarySupplementCoordinatesR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

section General
variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
  (e : A ≃* B) (U : Subgroup A) (eta : Irr U) (V : Subgroup B) (zeta : Irr V)
  (eU : U ≃* V) (hU : ∀ u, (eU u).val = e u.val)
  (heta : ∀ u, zeta (eU u) = eta u)

include hU heta in
theorem pairing_subgroupEquiv (f : B → ℂ) :
    characterInnerProduct (eta : U → ℂ) (fun u => f (e u.val)) =
      characterInnerProduct (zeta : V → ℂ) (fun v => f v.val) := by
  have hp := VirtualFiberProduct.pairing_comp_equiv eU (zeta : V → ℂ) (fun v => f v.val)
  change characterInnerProduct (fun u : U => zeta (eU u)) (fun u => f (eU u).val) = _ at hp
  simpa only [heta, hU] using hp

include hU heta in
theorem full_innerProduct_subgroupEquiv (theta : Irr A) (psi : Irr B)
    (hchar : ∀ x, theta x = psi (e x))
    (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta)) :
    InnerProduct (automorphisms psi) (lowerAutomorphisms psi V zeta) := by
  have hV : V = OrdinarySelectorCoordinateTransportR6.upper e U := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := eU.surjective ⟨x, hx⟩
      exact ⟨u.val, u.property, (hU u).symm.trans (congrArg Subtype.val hu)⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hU ⟨u, hu⟩) ▸ (eU ⟨u, hu⟩).property
  cases hV
  have heU : eU = OrdinarySelectorCoordinateTransportR6.upperEquiv e U := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    exact hU u
  subst eU
  have hzeta : zeta = OrdinarySelectorCoordinateTransportR6.eta e U eta := by
    ext v
    obtain ⟨u, rfl⟩ := (OrdinarySelectorCoordinateTransportR6.upperEquiv e U).surjective v
    rw [heta, OrdinarySelectorCoordinateTransportR6.eta_original]
  subst zeta
  exact OrdinarySelectorSupplementTransportR6.full_innerProduct_transport
    e U eta theta psi hchar hproduct
end General

section Unequal
open CenteredStandardSpecialUnitaryR3 UnipotentCharacterCoordinatesR3
open OrdinaryUnequalLengthsR6 FiniteSourceTwoColourTorusR6
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a b : ℕ) (hab : b < a)

local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unequalAmbientEquiv : SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (lengths k a b) ≃*
    standardSU F K hquad (rank k a b) :=
  (standardSpecialUnitaryEquiv F K hquad (lengths k a b)).trans
    (OrdinaryUnequalSelectorCoordinatesR6.unitaryEquiv F K hquad k a b hab)

def unequalUpperEquiv : SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b) ≃*
    OrdinaryUnequalSelectorCoordinatesR6.unitaryUpper F K hquad k a b hab :=
  ((specialUnitaryEquiv F K hquad (lengths k a b) 1 zero_lt_one).symm.trans
    (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad (lengths k a b))).trans
      (OrdinarySelectorCoordinateTransportR6.upperEquiv
        (OrdinaryUnequalSelectorCoordinatesR6.unitaryEquiv F K hquad k a b hab)
        (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)))

theorem unequalUpperEquiv_val (u : SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)) :
    (unequalUpperEquiv F K hquad k a b hab u).val = unequalAmbientEquiv F K hquad k a b hab u.val := by
  obtain ⟨v, rfl⟩ := (specialUnitaryEquiv F K hquad (lengths k a b) 1 zero_lt_one).surjective u
  simp only [unequalUpperEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    specialUnitaryEquiv_val]
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem unequalEta_original (u : SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)) :
    OrdinaryUnequalSelectorCoordinatesR6.unitaryEta F K hquad k a b hab p
        (unequalUpperEquiv F K hquad k a b hab u) =
      SourceUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p u := by
  obtain ⟨v, rfl⟩ := (specialUnitaryEquiv F K hquad (lengths k a b) 1 zero_lt_one).surjective u
  simp only [OrdinaryUnequalSelectorCoordinatesR6.unitaryEta, unequalUpperEquiv,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply, SourceUnitaryStaircaseIsotypicR3.eta_original]
  exact (OrdinarySelectorCoordinateTransportR6.eta_original
    (OrdinaryUnequalSelectorCoordinatesR6.unitaryEquiv F K hquad k a b hab) _ _
      (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad (lengths k a b) v)).trans
    (upperEta_original F K hquad (lengths k a b) p v)

theorem unequal_ambient_square
    (u : SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (lengths k a b)) :
    SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (lengths k a b)
        (rank k a b) (sum_lengths_rank k a b hab.le)
        (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (lengths k a b) u) =
      toGU F K hquad (rank k a b) (unequalAmbientEquiv F K hquad k a b hab u) :=
  OrdinaryUnitaryDatumCoordinatesR6.ambient_square F K hquad (lengths k a b)
    (rank k a b) (sum_lengths_rank k a b hab.le) u
end Unequal
end Feit.OrdinaryUnitarySupplementCoordinatesR6
