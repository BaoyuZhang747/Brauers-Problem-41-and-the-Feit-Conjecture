import Feit.CyclicLiftPowerTerminalR23
import Feit.CoinducedCentralScalarsR22

/-! Centralization determines the field pullback and makes the SAME lower
representation scalar. At a lift-return exponent, the terminal operator on
coinduced functions has that same scalar. The terminal evaluation is an
intermediate law supplied by the existing theta theorem, not a scalar input. -/
noncomputable section
namespace Feit.CyclicLiftCentralizerScalarR23
open CyclicAutomorphismAmbient (Ambient normal generatorAut)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftPowerTerminalR23 (purePower purePower_val)

variable {G : Type*} [Group G] [Fintype G] (phi : MulAut G)

theorem normal_commutation (c : Ambient phi)
    (hc : c ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) (x : G) :
    x * c.left = c.left * c.right.val x := by
  have hx : SemidirectProduct.inl x ∈ normal phi := by
    change (SemidirectProduct.inl x : Ambient phi).right = 1
    rfl
  have h := congrArg SemidirectProduct.left
    ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl x) hx)
  simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, map_one, MulAut.one_apply, Subgroup.subtype_apply] using h

theorem right_eq_conj_inv (c : Ambient phi)
    (hc : c ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) :
    c.right.val = MulAut.conj c.left⁻¹ := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.conj_apply, inv_inv]
  calc
    c.right.val x = c.left⁻¹ * (c.left * c.right.val x) :=
      (inv_mul_cancel_left c.left (c.right.val x)).symm
    _ = c.left⁻¹ * (x * c.left) :=
      congrArg (fun y => c.left⁻¹ * y) (normal_commutation phi c hc x).symm
    _ = c.left⁻¹ * x * c.left := (mul_assoc _ _ _).symm

theorem right_fixes_left (c : Ambient phi)
    (hc : c ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) :
    c.right.val c.left = c.left := by
  exact (mul_left_cancel (normal_commutation phi c hc c.left)).symm

theorem pullback_mul_left (c : Ambient phi)
    (hc : c ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) (x : G) :
    c.right.val.symm (x * c.left) = c.left * x := by
  apply c.right.val.injective
  rw [MulEquiv.apply_symm_apply, map_mul, right_fixes_left phi c hc]
  exact normal_commutation phi c hc x

variable (L : Subgroup G) (n : G)

def lowerPower (m : ℕ) (hpow : n ^ m ∈ L) (g : L) : carrier phi L n :=
  lowerHom phi L n g * purePower phi L n m hpow

theorem lowerPower_val (hfix : phi n = n) (m : ℕ) (hpow : n ^ m ∈ L) (g : L) :
    (lowerPower phi L n m hpow g : Ambient phi) =
      SemidirectProduct.inl g.val * SemidirectProduct.inr (generatorAut phi ^ m) := by
  change SemidirectProduct.inl g.val * (purePower phi L n m hpow : Ambient phi) = _
  rw [purePower_val phi L n hfix]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (rho : Representation ℂ L V) (Xi : Representation ℂ (carrier phi L n) V)
  (hext : ∀ l : L, Xi (lowerHom phi L n l) = rho l)

include hext in
theorem lower_commutes (c : carrier phi L n)
    (hc : (c : Ambient phi) ∈ Subgroup.centralizer (normal phi : Set (Ambient phi)))
    (l : L) : (Xi c).comp (rho l) = (rho l).comp (Xi c) := by
  change Xi c * rho l = rho l * Xi c
  rw [← hext, ← map_mul, ← map_mul]
  apply congrArg Xi
  apply Subtype.ext
  have hl : SemidirectProduct.inl l.val ∈ normal phi := by
    change (SemidirectProduct.inl l.val : Ambient phi).right = 1
    rfl
  exact ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl l.val) hl).symm

variable [FiniteDimensional ℂ V] [Representation.IsIrreducible rho]

include hext in
theorem exists_lower_scalar (c : carrier phi L n)
    (hc : (c : Ambient phi) ∈ Subgroup.centralizer (normal phi : Set (Ambient phi))) :
    ∃ a : ℂˣ, Xi c = (a : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨a, ha⟩ := scalar_linearMap_of_commutes rho (Xi c)
    (lower_commutes phi L n rho Xi hext c hc)
  letI : Nontrivial rho.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) rho.asModule
  letI : Nontrivial V := rho.asModuleEquiv.symm.toEquiv.nontrivial
  have ha0 : a ≠ 0 := by
    intro hz
    have hzero : Xi c = 0 := by simpa only [hz, zero_smul] using ha
    exact (Xi.asGroupHom c).ne_zero hzero
  exact ⟨Units.mk0 a ha0, ha⟩

variable (P : Subgroup G) (hLP : L ≤ P) (projection : P →* L)
  (hprojection : ∀ l : L, projection (Subgroup.inclusion hLP l) = l)

local notation "CP" => Representation.coindV P.subtype (rho.comp projection)
local notation "RC" => Representation.coind P.subtype (rho.comp projection)

include hext hLP hprojection in
theorem coind_terminal_apply (hfix : phi n = n) (m : ℕ) (hpow : n ^ m ∈ L)
    (g : L) (hc : (lowerPower phi L n m hpow g : Ambient phi) ∈
      Subgroup.centralizer (normal phi : Set (Ambient phi)))
    (D : Module.End ℂ CP)
    (hD : ∀ (f : CP) (x : G), (D f).val x =
      Xi (purePower phi L n m hpow) (f.val ((phi ^ m).symm x)))
    (f : CP) (x : G) :
    (((RC) g.val * D) f).val x = Xi (lowerPower phi L n m hpow g) (f.val x) := by
  have hpull : (phi ^ m).symm (x * g.val) = g.val * x := by
    have h := pullback_mul_left phi (lowerPower phi L n m hpow g) hc x
    rw [lowerPower_val phi L n hfix m hpow g] at h
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, MulAut.one_apply, one_mul, mul_one] at h
    exact h
  have hfixg : (phi ^ m) g.val = g.val := by
    have h := right_fixes_left phi (lowerPower phi L n m hpow g) hc
    rw [lowerPower_val phi L n hfix m hpow g] at h
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, MulAut.one_apply, one_mul, mul_one] at h
    exact h
  have hcomm : purePower phi L n m hpow * lowerHom phi L n g =
      lowerHom phi L n g * purePower phi L n m hpow := by
    apply Subtype.ext
    change (purePower phi L n m hpow : Ambient phi) * SemidirectProduct.inl g.val =
      SemidirectProduct.inl g.val * (purePower phi L n m hpow : Ambient phi)
    rw [purePower_val phi L n hfix]
    apply SemidirectProduct.ext
    · change 1 * (phi ^ m) g.val = g.val * 1
      simpa only [one_mul, mul_one] using hfixg
    · change (generatorAut phi ^ m) * 1 = 1 * (generatorAut phi ^ m)
      rw [mul_one, one_mul]
  have hf := f.property (Subgroup.inclusion hLP g) x
  change f.val (g.val * x) = rho (projection (Subgroup.inclusion hLP g)) (f.val x) at hf
  rw [hprojection] at hf
  change (D f).val (x * g.val) = _
  rw [hD, hpull, hf, ← hext]
  change (Xi (purePower phi L n m hpow) * Xi (lowerHom phi L n g)) (f.val x) = _
  rw [← map_mul, hcomm]
  rfl

include hext hLP hprojection in
theorem exists_common_scalar (hfix : phi n = n) (m : ℕ) (hpow : n ^ m ∈ L)
    (g : L) (hc : (lowerPower phi L n m hpow g : Ambient phi) ∈
      Subgroup.centralizer (normal phi : Set (Ambient phi)))
    (D : Module.End ℂ CP)
    (hD : ∀ (f : CP) (x : G), (D f).val x =
      Xi (purePower phi L n m hpow) (f.val ((phi ^ m).symm x))) :
    ∃ a : ℂˣ,
      Xi (lowerPower phi L n m hpow g) = (a : ℂ) • (1 : Module.End ℂ V) ∧
      (RC) g.val * D = (a : ℂ) • (1 : Module.End ℂ CP) := by
  obtain ⟨a, ha⟩ := exists_lower_scalar phi L n rho Xi hext _ hc
  refine ⟨a, ha, ?_⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  rw [coind_terminal_apply phi L n rho Xi hext P hLP projection hprojection
    hfix m hpow g hc D hD f x, ha]
  rfl

end Feit.CyclicLiftCentralizerScalarR23
