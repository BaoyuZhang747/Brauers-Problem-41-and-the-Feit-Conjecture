import Feit.EvenDOriginalAmbientFibreR44
import Feit.EvenDOriginalVirtualMatchedR44
import Feit.F4EqualVirtualProjectorR35

/-! Original A2 coefficient-one labels: project the two actual total
cohomological characters only on their right tori, retaining the full
original actor B. The literal ordinary restriction formulas and the two
Lusztig coefficients produce the original signed tensor, its field and
coefficient one. No desired virtual character or pairing is an input.
The middle label of multiplicity two still requires the separate 4 minus 3
construction; this theorem does not silently include it. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalA2ProjectedVirtualR47
open VirtualFiberProduct F4EqualVirtualProjectorR35 IsotypicStabilizerTraceR2

variable {S B GU CohLower : Type} [Group S] [Group B] [Group GU] [Group CohLower]
  [Finite S] [Finite B] [Finite GU] [Finite CohLower]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (TU : Subgroup GU) (TL : Subgroup CohLower) (etaU : Irr TU) (etaL : Irr TL)
  (jU : S ⋊[a] B →* stabilizer TU etaU)
  (jL : M ⋊[b] B →* stabilizer TL etaL)
  (omegaU : VirtualCharacter GU) (omegaL : VirtualCharacter CohLower)

local instance : Fintype TU := Fintype.ofFinite _
local instance : Fintype TL := Fintype.ofFinite _
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (M ⋊[b] B) :=
  Finite.of_equiv (M × B) SemidirectProduct.equivProd.symm

local notation "U" => projected TU etaU jU omegaU
local notation "W" => projected TL etaL jL omegaL
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "betaN" => EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab

/-- The original normal trace comparison identifies both projected normal
restrictions; their actual coefficients epsilon and one yield the original
coefficient-one virtual on the literal branch fibre. -/
theorem exists_original_projected_virtual
    (hdegreeU : etaU.degree=1) (hdegreeL : etaL.degree=1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (htraceU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)=
        VirtualCharacter.character RU n)
    (htraceL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl m)) * t)=
        VirtualCharacter.character RL m)
    (chi : Irr S) (beta : Irr M) (epsilon : ℤ) (hepsilon : epsilon*epsilon=1)
    (hupper : RU chi=epsilon) (hlower : RL beta=1)
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g=(z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g=(z : ℂ))
    (hetaU : etaU.field ≤ beta.field) (hetaL : etaL.field ≤ beta.field) :
    ∃ v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L),
      (∀ z, VirtualCharacter.character v z ∈ (betaN beta).field) ∧
      characterInnerProduct
        (fun x : N × (N).subgroupOf L => VirtualCharacter.character v
          (VirtualDiagonalCentralizer.normalProductInclusion N L x))
        (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 * star (betaN beta x.2))=1 := by
  have hU (n : S) : VirtualCharacter.character U (SemidirectProduct.inl n)=
      VirtualCharacter.character RU n := by
    rw [F4EqualVirtualProjectorR35.character_formula,Irr.apply_one,hdegreeU,Nat.cast_one,one_div]
    exact htraceU n
  have hL (m : M) : VirtualCharacter.character W (SemidirectProduct.inl m)=
      VirtualCharacter.character RL m := by
    rw [F4EqualVirtualProjectorR35.character_formula,Irr.apply_one,hdegreeL,Nat.cast_one,one_div]
    exact htraceL m
  let V : VirtualCharacter (EvenDOriginalActorTensorR44.D a b) :=
    epsilon • EvenDOriginalActorTensorR44.tensor a b U W
  have hV (x : EvenDOriginalActorTensorR44.D a b) :
      VirtualCharacter.character V x ∈ beta.field := by
    simp only [V,VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul]
    apply beta.field.mul_mem (beta.field.intCast_mem epsilon)
    exact EvenDOriginalActorTensorR44.tensor_field a b U W beta.field
      (values_mem_of_integer TU etaU jU omegaU hintsU beta.field hetaU)
      (values_mem_of_integer TL etaL jL omegaL hintsL beta.field hetaL) x
  have hp0 := EvenDOriginalActorTensorR44.coefficient_from_restrictions a b U W RU RL
    hU hL chi beta epsilon 1 (by simpa only [mul_one] using hupper) hlower
  have hp : characterInnerProduct
      (fun x : S × M => VirtualCharacter.character V (SemidirectProduct.inl x))
      (fun x => chi x.1 * star (beta x.2))=1 := by
    letI : Fintype (S × M) := Fintype.ofFinite _
    rw [characterInnerProduct_comm]
    simp only [V,VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul]
    have hs : characterInnerProduct (fun x : S × M => chi x.1 * star (beta x.2))
        (fun x => (epsilon : ℂ) * VirtualCharacter.character
          (EvenDOriginalActorTensorR44.tensor a b U W) (SemidirectProduct.inl x))=
        (epsilon : ℂ) * characterInnerProduct
          (fun x : S × M => chi x.1 * star (beta x.2))
          (fun x => VirtualCharacter.character
            (EvenDOriginalActorTensorR44.tensor a b U W) (SemidirectProduct.inl x)) := by
      unfold characterInnerProduct
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      ring
    rw [hs,hp0]
    have he : (epsilon : ℂ)*(epsilon : ℂ)=1 := by exact_mod_cast hepsilon
    simpa only [mul_one,Int.cast_one] using he
  refine ⟨EvenDOriginalAmbientFibreR44.fibreVirtual a M b hab V,?_,?_⟩
  · intro z
    rw [EvenDOriginalVirtualMatchedR44.lowerCharacter,VirtualCentralizer.pullbackIrr_field]
    exact EvenDOriginalAmbientFibreR44.fibreVirtual_field a M b hab V beta.field hV z
  · exact (EvenDOriginalAmbientFibreR44.fibreVirtual_pairing a M b hab V chi beta).trans hp

end Feit.EvenDOriginalA2ProjectedVirtualR47
