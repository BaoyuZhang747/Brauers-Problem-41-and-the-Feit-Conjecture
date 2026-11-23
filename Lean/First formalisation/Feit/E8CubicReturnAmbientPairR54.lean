import Feit.E8CubicOriginalUpperReturnR51
import Feit.E8OriginalAmbientPairR37

/-! The original cubic upper-return calculation is applied to the same
extension used by the ambient matched pair. The product subgroup has orders
3 and m, and the root-modulus condition is on the same residual character b.
No quotient-line return or matched-pair result is a premise. Original torus
geometry, the extension and its scalar factorization remain internal inputs.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicReturnAmbientPairR54
open CyclicNormCarrier CyclicNormExtensionReturns CyclotomicKummerCocycle
  E8CubicOriginalLeastConductorR51

variable {S G H : Type*} [Group S] [Finite S] [Group G] [Group H]
  (phi : MulAut S)
local notation "A" => CyclicAutomorphismAmbient.Ambient phi
local notation "N" => CyclicAutomorphismAmbient.normal phi

/-- The exact normal-subgroup trace of the prescribed character. -/
def normalCharacter (chi : Irr S) : Irr N :=
  Irr.ofOrdinary (chi.realization.pullbackOfEquiv
    (CyclicAutomorphismAmbient.normalEquiv phi).symm)

/-- An extension of that trace restricts to the same original chi. -/
theorem extension_restricts (chi : Irr S)
    (X : CharacterExtensions N (normalCharacter phi chi)) (s : S) :
    X.val (SemidirectProduct.inl s) = chi s := by
  have hx := X.property (CyclicAutomorphismAmbient.normalEquiv phi s)
  change X.val (SemidirectProduct.inl s) =
    chi.realization.character ((CyclicAutomorphismAmbient.normalEquiv phi).symm
      (CyclicAutomorphismAmbient.normalEquiv phi s)) at hx
  rw [MulEquiv.symm_apply_apply, Irr.realization_character] at hx
  exact hx

/-- Same-X cubic return followed by the retained original ambient pair.
The lower line, its two generator values, the upper trace and lower field
are all retained; the old hupper premise is constructed inside the proof. -/
theorem exists_original_cubic_pair
    (chi : Irr S) (X : CharacterExtensions N (normalCharacter phi chi))
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (htheta : (normalCharacter phi chi).field ≤ K)
    (L : Subgroup A) (h : A) (hLN : L ≤ N)
    (hc : h ∈ Subgroup.centralizer (L : Set A))
    (f : ℕ) (hperiod : period N h = f)
    (hq : QuotientGroup.mk' N h = CyclicAutomorphismAmbient.generator phi)
    (e : G × H ≃* L) (g : G) (y : H)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hy : ∀ x, x ∈ Subgroup.zpowers y)
    (m : ℕ) (hm : 0 < m) (hgo : orderOf g = 3) (hyo : orderOf y = m)
    (hpower : h ^ f = (e (g, 1) : A))
    (xi zeta : ℂˣ) (hxi : IsPrimitiveRoot (xi : ℂ) 3)
    (hzeta : IsPrimitiveRoot (zeta : ℂ) m)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ f = xi)
    (hLower : cyclotomicField (Nat.lcm 3 m) ≤ cyclotomicClosure)
    (hKL : K ≤ cyclotomicField (Nat.lcm 3 m))
    (hB : BrauerRealisationInput A)
    (hC : Subgroup.centralizer (N : Set A) = ⊥) (hproper : L < N)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : ∀ delta,
      E8CubicOriginalPhaseR51.scalarReturn N (normalCharacter phi chi) X K hK htheta hB h delta =
        ratio alpha delta.val * b delta)
    (hmod : RootModulus K hK b m) :
    ∃ mu : carrier L h →* ℂˣ,
    ∃ P : CyclotomicMatchedPairData N (carrier L h)
      (chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv phi).symm)
      (conjugationImage N),
      mu (generator L h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
      mu (Subgroup.inclusion (le_carrier L h) (e (g, 1))) = xi ∧
      mu (Subgroup.inclusion (le_carrier L h) (e (1, y))) = zeta ∧
      P.alpha.field = cyclotomicField (Nat.lcm 3 m) ∧ P.lowerDimension = 1 ∧
      (∀ a : A, (P.upper.character a : ℂ) = X.val a) ∧
      (∀ u : carrier L h, (P.lower.character u : ℂ) = (mu u : ℂ)) := by
  apply E8OriginalAmbientPairR37.exists_original_pair phi chi X.val
    (extension_restricts phi chi X) L h hLN hc f hperiod hq e g y hg hy
    3 m (by decide) hm hgo hyo hpower xi zeta hxi hzeta alpha halpha hLower
    hB hC hproper
  intro tau
  obtain ⟨ell, hell, hvalue⟩ :=
    E8CubicOriginalUpperReturnR51.original_upper_return K
      (cyclotomicField (Nat.lcm 3 m)) hK hLower hKL N
      (normalCharacter phi chi) X htheta hB h alpha b hfactor m hmod
      (cyclotomicField_le_of_dvd (Nat.dvd_lcm_right 3 m)) tau
  refine ⟨ell, hell, ?_⟩
  rw [hq] at hvalue
  exact hvalue

end Feit.E8CubicReturnAmbientPairR54
