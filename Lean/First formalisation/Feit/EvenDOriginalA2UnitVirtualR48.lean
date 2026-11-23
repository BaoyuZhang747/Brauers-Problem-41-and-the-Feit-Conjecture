import Feit.EvenDOriginalA2ProjectedVirtualR47

/-! Both original A2 labels whose DL coefficient is a unit. In the twisted
case the Steinberg coefficient is minus one, so it must not be omitted by
an assumption that the lower coefficient equals plus one. Scale BOTH total
virtual traces by the same original unit m; their coefficients become epsilon
and one, while integrality, parameters, actor maps and fields are unchanged.
The retained coefficient-one producer then gives the required original virtual.
The middle coefficient two is still handled by its separate 4 minus 3 argument. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalA2UnitVirtualR48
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

theorem exists_original_unit_virtual
    (hdegreeU : etaU.degree=1) (hdegreeL : etaL.degree=1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (htraceU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)=
        VirtualCharacter.character RU n)
    (htraceL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl m)) * t)=
        VirtualCharacter.character RL m)
    (chi : Irr S) (beta : Irr M) (epsilon m : ℤ) (hepsilon : epsilon*epsilon=1) (hm : m*m=1)
    (hupper : RU chi=epsilon*m) (hlower : RL beta=m)
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g=(z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g=(z : ℂ))
    (hetaU : etaU.field ≤ beta.field) (hetaL : etaL.field ≤ beta.field) :
    ∃ v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L),
      (∀ z, VirtualCharacter.character v z ∈ (betaN beta).field) ∧
      characterInnerProduct
        (fun x : N × (N).subgroupOf L => VirtualCharacter.character v
          (VirtualDiagonalCentralizer.normalProductInclusion N L x))
        (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 * star (betaN beta x.2))=1 := by
  have htraceUs (n : S) : (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character (m • omegaU)
        (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)=
      VirtualCharacter.character (m • RU) n := by
    simp only [VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul]
    calc
      _ = (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, (m : ℂ) * (etaU t⁻¹ *
          VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = (m : ℂ) * ((Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
          VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)) := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by rw [htraceU n]
  have htraceLs (n : M) : (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character (m • omegaL)
        (inclusion TL etaL (jL (SemidirectProduct.inl n)) * t)=
      VirtualCharacter.character (m • RL) n := by
    simp only [VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul]
    calc
      _ = (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, (m : ℂ) * (etaL t⁻¹ *
          VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl n)) * t)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = (m : ℂ) * ((Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
          VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl n)) * t)) := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by rw [htraceL n]
  have hupperS : (m • RU) chi=epsilon := by
    change m * RU chi=epsilon
    rw [hupper]
    calc
      m*(epsilon*m)=epsilon*(m*m) := by ring
      _ = epsilon := by rw [hm,mul_one]
  have hlowerS : (m • RL) beta=1 := by
    change m * RL beta=1
    rw [hlower,hm]
  have hintsUs (g : GU) : ∃ z : ℤ,
      VirtualCharacter.character (m • omegaU) g=(z : ℂ) := by
    obtain ⟨z,hz⟩ := hintsU g
    refine ⟨m*z,?_⟩
    simp only [VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul,hz,Int.cast_mul]
  have hintsLs (g : CohLower) : ∃ z : ℤ,
      VirtualCharacter.character (m • omegaL) g=(z : ℂ) := by
    obtain ⟨z,hz⟩ := hintsL g
    refine ⟨m*z,?_⟩
    simp only [VirtualCharacter.character_zsmul,Pi.smul_apply,zsmul_eq_mul,hz,Int.cast_mul]
  exact EvenDOriginalA2ProjectedVirtualR47.exists_original_projected_virtual
    a M b hab TU TL etaU etaL jU jL (m • omegaU) (m • omegaL)
    hdegreeU hdegreeL (m • RU) (m • RL) htraceUs htraceLs chi beta epsilon
    hepsilon hupperS hlowerS hintsUs hintsLs hetaU hetaL

end Feit.EvenDOriginalA2UnitVirtualR48
