import Feit.ConductorWidthMonomialNormalForm
import Feit.ConductorWidthMonomialTrace
import Feit.ConductorWidthMonomialFactors
import Feit.ConductorWidthMonomialField

/-! # Actual character values indexed by the original binary code

The character below is the trace of the explicit faithful irreducible
representation already constructed. Every value is a rational multiple
of its codeword's Gauss product, and every codeword occurs with nonzero
rational coefficient. No character values or support identifications are
assumed as external inputs.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

def complexCyclicAddChar (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ :=
  ((Units.coeHom ℂ).comp (coefficient m)).compAddChar (cyclicAddChar m)

theorem complexCyclicAddChar_injective (m : ℕ) [NeZero m] :
    Function.Injective (complexCyclicAddChar m) := by
  intro a b hab
  apply ZMod.val_injective m
  apply (cyclotomicRoot_primitive m).pow_inj (ZMod.val_lt a) (ZMod.val_lt b)
  simpa only [complexCyclicAddChar, MonoidHom.compAddChar_apply,
    Function.comp_apply, MonoidHom.comp_apply, Units.coeHom_apply, cyclicAddChar_apply,
    map_pow, Units.val_pow_eq_pow_val] using hab

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p))

def gaussAddChar (i : I) : AddChar (ZMod (p i)) ℂ :=
  crtLocalAddChar p hcop (complexCyclicAddChar (∏ i, p i)) i

theorem gaussAddChar_primitive (i : I) : (gaussAddChar p hcop i).IsPrimitive :=
  crtLocalAddChar_primitive p hcop _ (complexCyclicAddChar_injective _) i

def gaussFactor (i : I) : ℂ := quadraticGauss (p i) (gaussAddChar p hcop i)

theorem gaussFactor_nonzero (hodd : ∀ i, p i ≠ 2) (i : I) : gaussFactor p hcop i ≠ 0 :=
  quadraticGauss_ne_zero (p i) (hodd i) _ (gaussAddChar_primitive p hcop i)

theorem gaussFactor_mem (i : I) : gaussFactor p hcop i ∈ cyclotomicField (p i) :=
  quadraticGauss_mem_cyclotomic (p i) _

theorem gaussFactor_irrational (hodd : ∀ i, p i ≠ 2) (i : I) :
    gaussFactor p hcop i ∉ (⊥ : IntermediateField ℚ ℂ) :=
  quadraticGauss_not_mem_bot (p i) (hodd i) _ (gaussAddChar_primitive p hcop i)

variable (B : Submodule Code.F₂ (I → Code.F₂))

abbrev primeCodeGroup := codeGroup (∏ i, p i) p (fun _ => Fact.out)
  (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B

def primeCodeCharacter : primeCodeGroup p B → ℂ :=
  (codeRepresentation (∏ i, p i) p (fun _ => Fact.out)
    (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B).character

theorem codeSigns_complex (s : Multiplicative B) (a : (ZMod (∏ i, p i))ˣ) :
    ((codeSigns p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B s a : ℂˣ) : ℂ) =
      ∏ i, quadraticComplex (p i) (unitCRT p hcop a i) ^ ((s.toAdd : I → Code.F₂) i).val := by
  rw [codeSigns_apply]
  change ((Units.coeHom ℂ).comp (rootsOfUnity 2 ℂ).subtype) (∏ i, _) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, unitCRT_apply]
  rfl

theorem codeNormalForm_character (ε : QuadraticSigns) (j : ZMod (∏ i, p i))
    (s : Multiplicative B) (b : (ZMod (∏ i, p i))ˣ) :
    (representation (regularAction (UnitIndex (∏ i, p i))) (coefficient (∏ i, p i))).character
      (normalForm (∏ i, p i) (codeSigns p (fun _ => Fact.out)
        (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B) ε j s b) =
      if b = 1 then ((ε : ℂˣ) : ℂ) *
        ∏ i, localTraceFactor (p i) (gaussAddChar p hcop i) ((s.toAdd : I → Code.F₂) i)
          (ZMod.prodEquivPi p hcop j i) else 0 := by
  classical
  rw [normalForm_character]
  split_ifs with hb
  · dsimp only [gaussAddChar]
    rw [← crtTrace_factor p hcop (complexCyclicAddChar (∏ i, p i))
      (fun i => (s.toAdd : I → Code.F₂) i) j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [codeSigns_complex p hcop B s a]
    exact mul_assoc _ _ _
  · rfl

theorem quadraticSign_rational (ε : QuadraticSigns) :
    ∃ r : ℚ, r ≠ 0 ∧ (r : ℂ) = ((ε : ℂˣ) : ℂ) := by
  have he : (((ε : ℂˣ) : ℂ)) ^ 2 = 1 := (mem_rootsOfUnity' 2 _).mp ε.property
  rcases sq_eq_one_iff.mp he with h | h
  · exact ⟨1, one_ne_zero, by simpa using h.symm⟩
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa using h.symm⟩

theorem every_character_value (hodd : ∀ i, p i ≠ 2) (g : primeCodeGroup p B) :
    ∃ s : Multiplicative B, ∃ r : ℚ, primeCodeCharacter p B g =
      (r : ℂ) * binaryProduct (gaussFactor p hcop) (s.toAdd : I → Code.F₂) := by
  obtain ⟨ε, j, s, b, hg⟩ := codeGroup_normalForm (∏ i, p i) p
    (fun _ => Fact.out) (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B g
  refine ⟨s, ?_⟩
  change ∃ r : ℚ, (representation (regularAction (UnitIndex (∏ i, p i)))
    (coefficient (∏ i, p i))).character (g : Ambient (∏ i, p i)) = _
  rw [hg, codeNormalForm_character p hcop B]
  by_cases hb : b = 1
  · rw [if_pos hb, localTraceFactors_product p hodd (gaussAddChar p hcop)
      (gaussAddChar_primitive p hcop)]
    obtain ⟨rε, _, hε⟩ := quadraticSign_rational ε
    refine ⟨rε * ∏ i, localRationalFactor (p i) ((s.toAdd : I → Code.F₂) i)
      (ZMod.prodEquivPi p hcop j i), ?_⟩
    simp only [Rat.cast_mul, hε, mul_assoc]
    rfl
  · exact ⟨0, by simp [hb]⟩

theorem every_codeword_occurs (hodd : ∀ i, p i ≠ 2) (s : Multiplicative B) :
    ∃ g : primeCodeGroup p B, ∃ r : ℚ, r ≠ 0 ∧ primeCodeCharacter p B g =
      (r : ℂ) * binaryProduct (gaussFactor p hcop) (s.toAdd : I → Code.F₂) := by
  let g : primeCodeGroup p B := ⟨normalForm (∏ i, p i)
    (codeSigns p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B) 1 1 s 1,
    normalForm_one_sign_mem (∏ i, p i) _ 1 s 1⟩
  obtain ⟨r, hr, hval⟩ := localTraceFactors_one p hodd (gaussAddChar p hcop)
    (gaussAddChar_primitive p hcop) (s.toAdd : I → Code.F₂)
  refine ⟨g, r, hr, ?_⟩
  change (representation (regularAction (UnitIndex (∏ i, p i))) (coefficient (∏ i, p i))).character
    (normalForm _ _ 1 1 s 1) = _
  rw [codeNormalForm_character p hcop B]
  simp only [if_pos rfl, OneMemClass.coe_one, Units.val_one, one_mul,
    map_one, Pi.one_apply, ite_true]
  exact hval

end Feit.ConductorWidth.Monomial
