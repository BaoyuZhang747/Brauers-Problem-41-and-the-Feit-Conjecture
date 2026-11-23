import Feit.ExceptionalProperLeviOriginalProofR35

/-!
Reusable source-data package for the existing original proper-Levi proof.
It is intended for the ordinary and exceptional G2/F4 family case selectors.

The fields are the original inclusion, pair normalizer, Frobenius correction
and raw ordinary-series/cohomology dictionary. The Lang normalizer, selected
lower character, upper extension, coefficient return and matched relation
are all derived by the existing theorem, and are not fields of this package.
Constructing this package for a named original family remains an explicit
application obligation; this module does not call that obligation published.
-/
noncomputable section
set_option Elab.async false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.OriginalProperLeviInputsR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open ExceptionalProperLeviOriginalConclusionR34

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable {p : ℕ} [CharP k p]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))
variable (i : H ⟶ G) [Mono i.hom.hom] (FH : End H) (F : End G)
variable [Fintype (fixedPoints k F)] (phi : MulAut (fixedPoints k F))
  (chi : Irr (fixedPoints k F))
variable {I : Type*} [MulAction (Subgroup.zpowers phi) I]
  (label : Irr (fixedPoints k F) → I)

local notation "Es" => MulAction.stabilizer (Subgroup.zpowers phi) (label chi)
local notation "Ec" => CyclicCharacterStabilizerR12.stabilizer phi chi

/-- Raw original data, before Lang normalization or choosing a lower character. -/
structure Input where
  label_covariance : ∀ (g : Subgroup.zpowers phi) (psi : Irr (fixedPoints k F)),
    label (Irr.automorphism g.val psi) = g • label psi
  exponent : ℕ
  automorphisms : G2OriginalIsolatedOddR29.FieldRecognition phi exponent
  tauH : End H
  sigma : End G
  domainH : FiniteModelSteinbergR11.Domain K k H FH
  domainG : FiniteModelSteinbergR11.Domain K k G sigma
  root : sigma ^ Nat.card Es = F
  y0 : fixedPoints k F
  corrected_square : tauH ≫ i = i ≫ (innerEnd k G y0.val * sigma)
  fixed_square : FH ≫ i = i ≫ F
  centre : Subgroup.center (base k ⟶ G.X) = ⊥
  action_value : fixedAut k G K sigma F
    (commute_of_power k G sigma F (Nat.card Es) root) domainG =
      phi ^ (orderOf phi / Nat.card Es)
  pairNormalizer : Subgroup (Ambient (phi ^ (orderOf phi / Nat.card Es)))
  original_word : CyclicLiftGeometryR14.lift
    (phi ^ (orderOf phi / Nat.card Es)) y0 ∈ pairNormalizer
  inner_part : InnerPartContained (S := fixedPoints k F)
    (phi ^ (orderOf phi / Nat.card Es)) pairNormalizer (fixedMap k i FH F fixed_square).range
  raw : ∀ (b : base k ⟶ H.X) (h : base k ⟶ G.X)
    (hb : pointEnd k FH b = b)
    (hpH : (innerEnd k H b * tauH) ^ Nat.card Es = FH)
    (hpG : (innerEnd k G (pointMap k i b * y0.val) * sigma) ^ Nat.card Es = F)
    (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0.val)
    (hf : pointEnd k F h = h),
    let j := conjugatedFixedMap k i FH F fixed_square h hf
    j.range.map (phi ^ (orderOf phi / Nat.card Ec)).toMonoidHom = j.range →
    0 < Nat.card Es / Nat.card Ec →
    (sigma ^ (Nat.card Es / Nat.card Ec)) ^ Nat.card Ec = F →
    RawOriginalData phi chi j.range k p

/-- Consume the original raw package with the already checked normalization
and finite endpoint. No branch conclusion is added among the hypotheses. -/
theorem original_relation (hp : p.Prime)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (D : Input K k (p := p) H G i FH F phi chi label) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      chi.realization (characterStabilizer chi)) := by
  have h := ExceptionalProperLeviOriginalConclusionR34.exists_original_relation
    K k H G i FH F phi chi label D.label_covariance hp D.exponent D.automorphisms
    hLang D.tauH D.sigma D.domainH D.domainG D.root D.y0 D.corrected_square
    D.fixed_square D.centre D.action_value hBrauer
  exact h D.pairNormalizer D.original_word D.inner_part D.raw

end Feit.OriginalProperLeviInputsR43
