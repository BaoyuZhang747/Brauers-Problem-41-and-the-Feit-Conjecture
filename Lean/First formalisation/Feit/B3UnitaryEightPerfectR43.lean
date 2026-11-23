import Feit.B3UnitaryEightOriginalR43
import Feit.StandardLinearCharacterCoordinatesR3
import Mathlib.GroupTheory.IsPerfect

/-! The original CF8 lower subgroup, discharging the remaining spinor-input
obligation by precise classical background. Kleidman--Liebeck, The Subgroup
Structure of the Finite Classical Groups (1990), the perfectness statement
immediately before Corollary 2.10.7 on printed p.51, applies to SL3(Fp),
including p=3. Its registered universal input is retained in
FiniteClassicalQuasisimplicityInputR6. Only this rank-three perfectness clause
is consumed here, with the literal original hyperbolic block.

The corrected regular matrix is already in SL3. The actual spinor map into
abelian squareclasses therefore vanishes on it. No rank-three spinor formula,
constructed lower subgroup, exact lower field, or matched-pair conclusion is
an input. The same fixed-prime-field inclusion and actual covering ambient
are retained. The CF8 upper-field case and full character stabilizer remain
separate original inputs. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryEightPerfectR43
open Matrix
open scoped MatrixGroups

open B3UnitaryEightOriginalR43 (Index correctedRegular correctedRegular_injective)

variable {F L D : Type*} [Field F] [Field L] [Algebra F L] [Group D]
  (basis : Module.Basis (Fin 2) F L)
  (block : GL Index F →* D)
  (theta : D →* OddOrthogonalSpinorTorusR34.SquareClasses F)
  (hSL3 : Group.IsPerfect (SpecialLinearGroup (Fin 3) F))

include hSL3 in
/-- Exact cited SL3 perfectness kills the actual spinor homomorphism on the
special-linear block. No GL3 spinor/determinant formula is assumed. -/
theorem special_spinor_one (g : SpecialLinearGroup Index F) :
    theta (block (SpecialLinearGroup.toGL g)) = 1 := by
  let e : SpecialLinearGroup Index F ≃* SpecialLinearGroup (Fin 3) F :=
    StandardLinearCharacterCoordinatesR3.specialReindex F finSumFinEquiv
  letI : Group.IsPerfect (SpecialLinearGroup (Fin 3) F) := hSL3
  letI : Group.IsPerfect (SpecialLinearGroup Index F) :=
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  let psi : SpecialLinearGroup Index F →*
      OddOrthogonalSpinorTorusR34.SquareClasses F := theta.comp (block.comp SpecialLinearGroup.toGL)
  letI : Group.IsPerfect psi.range := Group.IsPerfect.range psi
  letI : IsMulCommutative psi.range := ⟨⟨fun x y => Subtype.ext (mul_comm (x : OddOrthogonalSpinorTorusR34.SquareClasses F) (y : OddOrthogonalSpinorTorusR34.SquareClasses F))⟩⟩
  letI : Subsingleton psi.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  have he : (⟨psi g, ⟨g, rfl⟩⟩ : psi.range) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val he

/-- The constructed element belongs to the actual spinor kernel. -/
def omegaTorus : Lˣ →* theta.ker :=
  ((block.comp SpecialLinearGroup.toGL).comp (correctedRegular basis)).codRestrict
    theta.ker (fun d => special_spinor_one block theta hSL3 (correctedRegular basis d))

theorem omegaTorus_injective (hblock : Function.Injective block) :
    Function.Injective (omegaTorus basis block theta hSL3) := by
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
  N.subtype.comp (iota.comp (omegaTorus basis block theta hSL3))

include hiota in
theorem ambientTorus_injective (hblock : Function.Injective block) :
    Function.Injective (ambientTorus basis block theta hSL3 N iota) :=
  Subtype.val_injective.comp (hiota.comp (omegaTorus_injective basis block theta hSL3 hblock))

theorem ambientTorus_mem (d : Lˣ) : ambientTorus basis block theta hSL3 N iota d ∈ N :=
  (iota (omegaTorus basis block theta hSL3 d)).property

include hprimeFixed in
theorem ambientTorus_commute (d : Lˣ) :
    Commute phi (ambientTorus basis block theta hSL3 N iota d) :=
  hprimeFixed (omegaTorus basis block theta hSL3 d)

variable [Finite F] [Finite L]

include block theta hSL3 hiota hprimeFixed in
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
  let u := ambientTorus b block theta hSL3 N iota d
  have huN : u ∈ N := ambientTorus_mem b block theta hSL3 N iota d
  have hu : orderOf u = 8 :=
    (orderOf_injective (ambientTorus b block theta hSL3 N iota)
      (ambientTorus_injective b block theta hSL3 N iota hiota hblock) d).trans hd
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
    exact ((ambientTorus_commute b block theta hSL3 N phi iota hprimeFixed d).zpow_right k).symm.eq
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
end Feit.B3UnitaryEightPerfectR43
