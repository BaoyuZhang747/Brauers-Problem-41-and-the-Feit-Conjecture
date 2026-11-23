import Feit.OrdinaryKernelSelectedConjugationR6
import Feit.CenteredUnitaryScalarPairsR3
import Feit.CenteredUnitaryUnipotentGenerationR3
import Feit.SourceUnitaryStaircaseIsotypicR3
import Feit.EmbeddedPairAutomorphismsR3
import Feit.CenteredUnitaryDatumCorrectionR3

/-! The actual signed GU action on the original signed SU coordinates and
the original U1/eta pair. The determinant kernel is proved to be exactly the
SU inclusion. Every stabilizer of the full integer-graded Jordan datum is
then proved to preserve that pair through its actual norm-one scalar
coordinates. Lengths are distinct and positive; none must be one. This is
the one-way datum-stabilizer-to-pair-stabilizer inclusion, not its converse.
No character selection, multiplicity, inertia or automorphism classification
is assumed. Source: unequal_staircases.tex167--185,203--219; uniform127--139. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnitaryDatumPairR6
open CenteredJordanSumR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryCayleyR2 CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryScalarGroupsR3 CenteredUnitaryAmbientDeterminantR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryDatumCorrectionR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

local instance : Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem inclusion_injective : Function.Injective (specialUnitaryInclusion F K hquad lengths) := by
  intro u v huv
  apply Subtype.ext
  exact congrArg (fun z : unitarySubgroup F K hquad lengths => z.val) huv

theorem determinant_ker : (ambientDet F K hquad lengths).ker =
    (specialUnitaryInclusion F K hquad lengths).range := by
  ext g
  constructor
  · intro hg
    have hd : ambientDet F K hquad lengths g = 1 := hg
    have hdet : g.val.val.det = 1 := congrArg (fun x : normOneUnits F K hquad => (x.val : K)) hd
    refine ⟨⟨g.val, (mem_specialUnitarySubgroup F K hquad lengths g.val).mpr
      ⟨(mem_unitarySubgroup F K hquad lengths g.val).mp g.property, hdet⟩⟩, ?_⟩
    rfl
  · rintro ⟨u, rfl⟩
    change ambientDet F K hquad lengths (specialUnitaryInclusion F K hquad lengths u) = 1
    apply Subtype.ext
    apply Units.ext
    exact ((mem_specialUnitarySubgroup F K hquad lengths u.val).mp u.property).2

def conjugation (g : unitarySubgroup F K hquad lengths) :
    MulAut (specialUnitarySubgroup F K hquad lengths) :=
  OrdinaryKernelSelectedConjugationR6.conjugation (ambientDet F K hquad lengths)
    (specialUnitaryInclusion F K hquad lengths) (inclusion_injective F K hquad lengths)
    (determinant_ker F K hquad lengths) g

theorem conjugation_val (g : unitarySubgroup F K hquad lengths)
    (u : specialUnitarySubgroup F K hquad lengths) :
    (conjugation F K hquad lengths g u).val = g.val * u.val * g.val⁻¹ := by
  exact congrArg Subtype.val (OrdinaryKernelSelectedConjugationR6.conjugation_original
    (ambientDet F K hquad lengths) (specialUnitaryInclusion F K hquad lengths)
    (inclusion_injective F K hquad lengths) (determinant_ker F K hquad lengths) g u)

theorem conjugation_scalar (hp : ∀ s, 0 < lengths s)
    (c : S → normOneUnits F K hquad) :
    conjugation F K hquad lengths
        ⟨normOneScalarHom F K hquad lengths c, (normOneScalarHom_mem F K hquad lengths hp c).1⟩ =
      scalarSpecialUnitary F K hquad lengths c hp := by
  apply MulEquiv.ext
  intro u
  apply Subtype.ext
  exact conjugation_val F K hquad lengths _ u

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem scalar_mem_pair (hp : ∀ s, 0 < lengths s) (c : S → normOneUnits F K hquad) :
    scalarSpecialUnitary F K hquad lengths c hp ∈
      EmbeddedPairAutomorphismsR3.pairStabilizer
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
        (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p) := by
  apply EmbeddedPairAutomorphismsR3.mem_of_equiv _ _
    (UnipotentCharacterCoordinatesR3.specialUnitaryEquiv F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p)
    (SourceUnitaryStaircaseIsotypicR3.eta_original F K hquad lengths p)
    (scalarSpecialUnitary F K hquad lengths c hp)
    (scalarFiltration F K hquad lengths c hp 1 zero_lt_one)
  · intro u
    apply Subtype.ext
    rfl
  · exact CenteredUnitaryScalarPairsR3.eta_invariant F K hquad lengths c hp p

theorem datum_stabilizer_mem_pair (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s)
    (s : MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths)) :
    conjugation F K hquad lengths s.val ∈
      EmbeddedPairAutomorphismsR3.pairStabilizer
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
        (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p) := by
  have hs : s.val.val ∈ unitaryCentralizer F K hquad lengths :=
    (le_of_eq (stabilizer_eq_centralizer F K hquad lengths hl hp)) s.property
  obtain ⟨c, hc⟩ := exists_normOne_scalars F K hquad lengths hp ⟨s.val.val, hs⟩
  have he : s.val =
      ⟨normOneScalarHom F K hquad lengths c, (normOneScalarHom_mem F K hquad lengths hp c).1⟩ :=
    Subtype.ext hc.symm
  rw [he, conjugation_scalar F K hquad lengths hp c]
  exact scalar_mem_pair F K hquad lengths p hp c

end Feit.OrdinaryUnitaryDatumPairR6
