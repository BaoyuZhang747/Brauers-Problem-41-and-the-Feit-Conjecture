import Feit.SourceScalarCyclotomicLabelsR6

/-! The actual cyclotomic-closure action on the whole source scalar group,
through the unchanged psi. Its restriction to every finite torus is the
already constructed finite-root power action. This makes comparisons between
the original and squared Frobenius independent of their different exponents.
No character covariance or label-return hypothesis is introduced. -/

noncomputable section
namespace Feit.SourceScalarClosureActionR6
open PrimeToRootConventionR4 SourceFiniteFieldConventionR5

def closureRoot (p : ℕ) (z : primeToRoots p ℂˣ) : cyclotomicClosure :=
  ⟨(z.val : ℂ), by
    obtain ⟨N,hN,_,hz⟩ := z.property
    exact cyclotomicField_le_closure hN (mem_cyclotomicField_of_pow_eq_one
      (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
        congrArg (fun u : ℂˣ => (u : ℂ)) hz))⟩

@[simp] theorem closureRoot_coe (p : ℕ) (z : primeToRoots p ℂˣ) :
    (closureRoot p z : ℂ) = (z.val : ℂ) := rfl

def closureUnit (p : ℕ) (z : primeToRoots p ℂˣ) : cyclotomicClosureˣ :=
  Units.mk0 (closureRoot p z) (by
    intro hz
    exact z.val.ne_zero (congrArg (fun u : cyclotomicClosure => (u : ℂ)) hz))

def coefficientRoot (p : ℕ) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (z : primeToRoots p ℂˣ) : primeToRoots p ℂˣ :=
  ⟨Units.map cyclotomicClosure.subtype.toMonoidHom
      (Units.map sigma.toMonoidHom (closureUnit p z)), by
    obtain ⟨N,hN,hNp,hz⟩ := z.property
    refine ⟨N,hN,hNp,?_⟩
    apply Units.ext
    change (sigma (closureRoot p z) : ℂ)^N = 1
    have he : closureRoot p z ^ N = 1 := by
      apply Subtype.ext
      exact congrArg (fun u : ℂˣ => (u : ℂ)) hz
    rw [← IntermediateField.coe_pow, ← map_pow, he, map_one]
    rfl⟩

@[simp] theorem coefficientRoot_coe (p : ℕ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (z : primeToRoots p ℂˣ) :
    ((coefficientRoot p sigma z).val : ℂ) = (sigma (closureRoot p z) : ℂ) := rfl

@[simp] theorem closureRoot_coefficient (p : ℕ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (z : primeToRoots p ℂˣ) :
    closureRoot p (coefficientRoot p sigma z) = sigma (closureRoot p z) := rfl

def rootAut (p : ℕ) (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    MulAut (primeToRoots p ℂˣ) where
  toFun := coefficientRoot p sigma
  invFun := coefficientRoot p sigma.symm
  left_inv z := by
    apply Subtype.ext
    apply Units.ext
    simp only [coefficientRoot_coe,closureRoot_coefficient,AlgEquiv.symm_apply_apply,
      closureRoot_coe]
  right_inv z := by
    apply Subtype.ext
    apply Units.ext
    simp only [coefficientRoot_coe,closureRoot_coefficient,AlgEquiv.apply_symm_apply,
      closureRoot_coe]
  map_mul' z w := by
    apply Subtype.ext
    apply Units.ext
    have he : closureRoot p (z*w) = closureRoot p z * closureRoot p w := rfl
    simp only [coefficientRoot_coe,he,map_mul,IntermediateField.coe_mul]
    rfl

def scalarAut (L : Type*) [Field L] (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : MulAut Lˣ :=
  (psi.trans (rootAut p sigma)).trans psi.symm

theorem scalarAut_psi (L : Type*) [Field L] (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : Lˣ) :
    psi (scalarAut L p psi sigma x) = coefficientRoot p sigma (psi x) :=
  psi.apply_symm_apply _

open FiniteTorusCharacterFourierR3 SourceScalarCyclotomicLabelsR6
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀ x,phi x=x^Q) (hQ : (Q:L)=0)
  (d : ℕ) (hd : 0<d) [Finite (fixedTorus phi d)]

theorem scalarAut_eq_power (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (x : fixedTorus phi d) :
    scalarAut L p psi sigma x.val =
      (scalarPower F L p psi phi Q hphi hQ d hd sigma x).val := by
  apply psi.injective
  apply Subtype.ext
  apply Units.ext
  rw [scalarAut_psi,coefficientRoot_coe]
  have he : closureRoot p (psi x.val) =
      (LinearCharacterGalois.closure
        (SourceScalarTorusConventionR4.character L p (torsionConvention F L p psi)
          phi Q hphi hQ d hd) x : cyclotomicClosure) := by
    apply Subtype.ext
    simp only [closureRoot_coe,LinearCharacterGalois.closure_coe,
      source_character_eq_psi]
  rw [he]
  exact CyclotomicClosureFiniteRootActionR6.source_psi_coefficient_power
    F L p psi phi Q hphi hQ d hd sigma x

include F hphi hQ hd in
theorem scalarAut_mem_iff (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (x : Lˣ) : scalarAut L p psi sigma x ∈ fixedTorus phi d ↔ x ∈ fixedTorus phi d := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (scalarPowerPermutation F L p psi phi Q hphi hQ d hd sigma).surjective
      ⟨scalarAut L p psi sigma x,hx⟩
    have he : scalarAut L p psi sigma y.val = scalarAut L p psi sigma x := by
      rw [scalarAut_eq_power F L p psi phi Q hphi hQ d hd]
      exact congrArg Subtype.val hy
    exact (scalarAut L p psi sigma).injective he ▸ y.property
  · intro hx
    rw [scalarAut_eq_power F L p psi phi Q hphi hQ d hd sigma ⟨x,hx⟩]
    exact (scalarPower F L p psi phi Q hphi hQ d hd sigma ⟨x,hx⟩).property

end Feit.SourceScalarClosureActionR6
