import Feit.G2OrderTwoOriginalCallerR31
import Feit.G2OriginalIsolatedNonsplitR30

/-!
The order-two and nonsplit order-three parts of the original isolated G2
argument, with source data supplied only for the selected actual branch.

The original defining prime and Frobenius period are shared. Order two may
use the exceptional period2f in characteristic3. In the nonsplit branch,
q=-1 modulo3 itself excludes characteristic3; the ordinary periodr=f and
f>0 are derived before the existing original Jordan/Lang endpoint is called.
No order-two parameter is required in characteristic2, and no split cubic
torus is required in the nonsplit case. There is no matched-pair, extension,
common-return or rationality conclusion among the fields below.

The input fields retain the precise existing original Jordan, torus and
Harish-Chandra source dictionaries. Selecting the correct source packet from
the complete isolated classification remains separate from this two-branch
native union; this file does not claim the split order-three case.
-/
noncomputable section
set_option Elab.async false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.G2OrderTwoNonsplitOriginalUnionR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2OriginalIsolatedNonsplitR30 G2IsolatedJordanAdapterR30
open G2IsolatedFieldParameterR30 LangFixedTransporterR3
open G2IsolatedRationalInversionR30

/-- Raw inputs for the SAME four-character order-two Jordan series. -/
structure OrderTwoInputs (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (chi : Irr (fixed (pointEnd L sigma) r)) where
  borel : G2OrderTwoOriginalCallerR31.QuadraticBorelData
    (automorphism (pointEnd L sigma) r hr)
  dual : Grp (Over (Spec (CommRingCat.of L)))
  dualFrobenius : End dual
  parameter : fixed (pointEnd L dualFrobenius) f
  parameter_order : orderOf parameter = 2
  jordan : G2OrderTwoJordanRationalityR30.Source
    (T := fixed (pointEnd L sigma) r) parameter
  relativeWeyl : Type
  [commutativeWeyl : CommGroup relativeWeyl]
  hecke : G2OrderTwoOriginalCallerR31.HeckeSource borel parameter jordan relativeWeyl
  occurrence : ∃ j : Fin 2 × Fin 2, jordan.character j = chi

attribute [instance] OrderTwoInputs.commutativeWeyl

/-- Raw torus/Jordan data for the SAME nonsplit order-three parameter.
Geometric and rational transporters, rationality and field invariance are
constructed by the retained native endpoint, not supplied here. -/
structure NonsplitInputs (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (chi : Irr (fixed (pointEnd L sigma) r)) where
  residue : p ^ f % 3 = 2
  dual : Grp (Over (Spec (CommRingCat.of L)))
  dualFrobenius : End dual
  dual_bijective : Function.Bijective (pointEnd L dualFrobenius)
  parameter : fixedSubgroup ((dualPointFrobenius L dual dualFrobenius dual_bijective) ^ f)
  parameter_order : orderOf parameter = 3
  jordan : JordanSource parameter (automorphism (pointEnd L sigma) r hr) (p ^ f)
  field_power : jordan.fieldPower = p
  field_parameter : jordan.fieldParameter = fieldParameter
    ((dualPointFrobenius L dual dualFrobenius dual_bijective) ^ f)
    (dualPointFrobenius L dual dualFrobenius dual_bijective)
    (power_commutes (dualPointFrobenius L dual dualFrobenius dual_bijective) f) parameter
  splitTorus : Subgroup (base L ⟶ dual.X)
  torus_frobenius : ∀ t : splitTorus,
    dualPointFrobenius L dual dualFrobenius dual_bijective (t : base L ⟶ dual.X) =
      (t : base L ⟶ dual.X) ^ p
  longest : base L ⟶ dual.X
  longest_inverts : ∀ t : splitTorus,
    longest * (t : base L ⟶ dual.X) * longest⁻¹ = (t : base L ⟶ dual.X)⁻¹
  conjugator : base L ⟶ dual.X
  parameter_in_torus :
    conjugator * (parameter : base L ⟶ dual.X) * conjugator⁻¹ ∈ splitTorus
  centralizer_lang : Function.Surjective (lang (centralizerFrobenius
    ((dualPointFrobenius L dual dualFrobenius dual_bijective) ^ f) parameter))
  power_centralizer_lang : Function.Surjective (lang (centralizerFrobenius
    ((dualPointFrobenius L dual dualFrobenius dual_bijective) ^ f) (parameter ^ p)))
  occurrence : ∃ j : Fin 3, jordan.character parameter j = chi

/-- Native original union with branch-dependent source inputs. The same
character and its full individual stabilizer survive either construction. -/
theorem original_relation
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r)
    (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
    [Fintype (fixed (pointEnd L sigma) r)] (hq : 3 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      (automorphism (pointEnd L sigma) r hr) r)
    (hcard : Nat.card (fixed (pointEnd L sigma) r) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (chi : Irr (fixed (pointEnd L sigma) r))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (data : OrderTwoInputs L G sigma f r hr chi ⊕
      NonsplitInputs p L G sigma f r hr chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  cases data with
  | inl D =>
    exact G2OrderTwoOriginalCallerR31.original_realization p L G sigma f r hr
      hperiod hq A D.borel D.dual D.dualFrobenius D.parameter D.parameter_order
      D.jordan D.relativeWeyl D.hecke hcard chi D.occurrence (hBrauer _) (hBrauer _)
  | inr D =>
    have hf : 0 < f := by
      rcases hperiod with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hp : p ≠ 3 := by
      intro hp
      have hmod := D.residue
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
      rw [hp, hj, pow_succ, Nat.mul_mod] at hmod
      norm_num at hmod
    have hrf : r = f := (hperiod.resolve_left (fun h => hp h.1)).2
    subst r
    exact G2OriginalIsolatedNonsplitR30.original_realization p L G sigma f hr
      hq D.residue A D.dual D.dualFrobenius D.dual_bijective D.parameter
      D.parameter_order D.jordan D.field_power D.field_parameter D.splitTorus
      D.torus_frobenius D.longest D.longest_inverts D.conjugator D.parameter_in_torus
      D.centralizer_lang D.power_centralizer_lang hcard chi D.occurrence
      (hBrauer _) (hBrauer _)

end Feit.G2OrderTwoNonsplitOriginalUnionR43
