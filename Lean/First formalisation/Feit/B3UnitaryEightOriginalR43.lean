import Feit.B3UnitaryFixedLowerR43
import Feit.FiniteFieldMatrixCarrier
import Feit.OddOrthogonalSpinorTorusR34
import Mathlib.NumberTheory.Multiplicity

/-!
The order-eight lower subgroup in `b3_small_rank.tex`, lines 777--785,
and its actual application to lines 787--798. Multiplication on F_(p^2)
is corrected by the inverse determinant on the third hyperbolic pair.
The retained hyperbolic-block spinor calculation puts this literal matrix in
Omega_7(p). The prime-field inclusion then supplies the field-fixed subgroup
of the original normal group. Its order, properness, primitive line, exact
field CF8, and the matched pair in the literal covering ambient are derived.

The precise structural inputs are the injective hyperbolic block, its
spinor formula, and the fixed prime-field Omega inclusion. Their original
coordinate derivation from the reflection formula is retained in resume34
odd-type-b-original-source-scope and its GL3 addendum; the block spinor
formula is not attributed as a verbatim theorem of Grove or Taylor. The upper CF8
case of the six unitary characters and the full stabilizer identification
remain separate inputs; no whole unitary-family theorem is claimed here.
-/

noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryEightOriginalR43
open Matrix
open scoped MatrixGroups

abbrev Index := Fin 2 ⊕ Fin 1

variable {F L D : Type*} [Field F] [Field L] [Algebra F L] [Group D]
  (basis : Module.Basis (Fin 2) F L)
  (block : GL Index F →* D)
  (theta : D →* OddOrthogonalSpinorTorusR34.SquareClasses F)
  (hspin : ∀ g, theta (block g) =
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range (GeneralLinearGroup.det g))

/-- The literal two-coordinate regular block and its determinant correction. -/
def correctedRegular : Lˣ →* SpecialLinearGroup Index F :=
  MatrixNormCarrier.correctedHom.comp (FiniteFieldMatrixCarrier.regular basis)

theorem correctedRegular_injective : Function.Injective (correctedRegular basis) :=
  MatrixNormCarrier.corrected_injective.comp (FiniteFieldMatrixCarrier.regular_injective basis)

include hspin in
theorem corrected_spinor_one (d : Lˣ) :
    theta (block (SpecialLinearGroup.toGL (correctedRegular basis d))) = 1 := by
  rw [hspin]
  have hd : GeneralLinearGroup.det
      (SpecialLinearGroup.toGL (correctedRegular basis d)) = 1 := by
    apply Units.ext
    exact (correctedRegular basis d).property
  rw [hd, map_one]

/-- The constructed element belongs to the actual spinor kernel. -/
def omegaTorus : Lˣ →* theta.ker :=
  ((block.comp SpecialLinearGroup.toGL).comp (correctedRegular basis)).codRestrict
    theta.ker (fun d => corrected_spinor_one basis block theta hspin d)

theorem omegaTorus_injective (hblock : Function.Injective block) :
    Function.Injective (omegaTorus basis block theta hspin) := by
  intro d e h
  apply correctedRegular_injective basis
  apply SpecialLinearGroup.toGL_injective
  apply hblock
  exact congrArg Subtype.val h

section ActualAmbient
variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (phi : A)
  (iota : theta.ker →* N) (hiota : Function.Injective iota)
  (hprimeFixed : ∀ s : theta.ker, Commute phi ((iota s : N) : A))

def ambientTorus : Lˣ →* A :=
  N.subtype.comp (iota.comp (omegaTorus basis block theta hspin))

include hiota in
theorem ambientTorus_injective (hblock : Function.Injective block) :
    Function.Injective (ambientTorus basis block theta hspin N iota) :=
  Subtype.val_injective.comp (hiota.comp (omegaTorus_injective basis block theta hspin hblock))

theorem ambientTorus_mem (d : Lˣ) : ambientTorus basis block theta hspin N iota d ∈ N :=
  (iota (omegaTorus basis block theta hspin d)).property

include hprimeFixed in
theorem ambientTorus_commute (d : Lˣ) :
    Commute phi (ambientTorus basis block theta hspin N iota d) :=
  hprimeFixed (omegaTorus basis block theta hspin d)

variable [Finite F] [Finite L]

include block theta hspin hiota hprimeFixed in
/-- This supplies the actual subgroup and character; neither its field nor
its matching relation is assumed. It uses the original prescribed upper model. -/
theorem exists_original_eight_pair
    (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2)
    (hblock : Function.Injective block)
    (hcomp : N.IsComplement' (Subgroup.zpowers phi))
    (hnoncomm : ¬ IsMulCommutative N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) 8)
    (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (hXField : X.val.field ≤ cyclotomicField 8)
    {E : Type*} [Group E] [Finite E]
    (pi : E →* A) (K : Subgroup E) [K.Normal]
    (hKN : K ≤ N.comap pi)
    (hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap pi K N hKN)) :
    ∃ u : A, u ∈ N ∧ orderOf u = 8 ∧ Subgroup.zpowers u < N ∧
      ∃ P : CyclotomicMatchedPairData K
        ((CyclicNormCarrier.carrier (Subgroup.zpowers u) phi).comap pi)
        (rho.pullback (MatchedSurjectivePullback.normalMap pi K N hKN) hsurj)
        (conjugationImage K),
        P.alpha.field = cyclotomicField 8 ∧
        P.upperDimension = r ∧ HEq P.upper (R.comp pi) ∧ P.lowerDimension = 1 := by
  let b := FiniteFieldMatrixCarrier.quadraticBasis p hp hF hL
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order L
    (show 8 ∣ Nat.card L - 1 by rw [hL]; exact Nat.eight_dvd_sq_sub_one_of_odd hodd)
  let u := ambientTorus b block theta hspin N iota d
  have huN : u ∈ N := ambientTorus_mem b block theta hspin N iota d
  have hu : orderOf u = 8 :=
    (orderOf_injective (ambientTorus b block theta hspin N iota)
      (ambientTorus_injective b block theta hspin N iota hiota hblock) d).trans hd
  let M := Subgroup.zpowers u
  have hMN : M ≤ N := Subgroup.zpowers_le.mpr huN
  have hproper : M < N := by
    refine lt_iff_le_and_ne.mpr ⟨hMN, ?_⟩
    intro he
    apply hnoncomm
    rw [← he]
    infer_instance
  have hfix : phi ∈ Subgroup.centralizer (M : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro m hm
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact ((ambientTorus_commute b block theta hspin N phi iota hprimeFixed d).zpow_right k).symm.eq
  let gen : M := ⟨u, Subgroup.mem_zpowers u⟩
  have hgen (x : M) : x ∈ Subgroup.zpowers gen := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
  have hgenOrder : orderOf gen = 8 :=
    (orderOf_injective M.subtype Subtype.val_injective gen).symm.trans hu
  let beta := CyclicCarrierValueField.cyclicLine gen hgen zeta hzeta hgenOrder
  have hbeta : characterField (fun m => (beta m : ℂ)) = cyclotomicField 8 :=
    CyclicCarrierValueField.cyclicLine_field gen hgen (by decide) zeta hzeta hgenOrder
  have hXF : X.val.field ≤ characterField (fun m => (beta m : ℂ)) := by
    rw [hbeta]
    exact hXField
  obtain ⟨P, hP, hr, hmodel, hlower⟩ :=
    B3UnitaryFixedLowerR43.exists_original_pullback N M phi hcomp hMN hfix beta
      rho X R hR hXF hproper hcentral pi K hKN hsurj
  exact ⟨u, huN, hu, hproper, P, hP.trans hbeta, hr, hmodel, hlower⟩

end ActualAmbient
end Feit.B3UnitaryEightOriginalR43
