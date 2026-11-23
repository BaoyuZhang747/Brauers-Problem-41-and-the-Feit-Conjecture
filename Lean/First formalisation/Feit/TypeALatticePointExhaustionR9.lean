import Feit.TypeALatticeSourceInjectivityR9
import Feit.TypeAProductPointExhaustionR9

/-! Exhaustion of the actual single-factor fixed projective diagonal torus
by its native lattice cokernel, with the SAME source convention. This says
nothing about fixed points outside that torus or recognition of stable tori. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticePointExhaustionR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeADiagonalPeriodR8
open TypeADiagonalTorusRepresentationR8 TypeALatticeProjectivePointsR8
open TypeAProductIntegralLogarithmR9 TypeAProductPointExhaustionR9
variable (I : Type*) [Fintype I] [DecidableEq I]

theorem integral_logarithm (i₀ : I) (d : ℤ) (hd : d≠0)
    (chi : Cocharacter I→+Additive ℂˣ) (htors : ∀y,d • chi y=0) :
    ∃a : Character I,∀y,chi y=rootPower d (pairing I a y) := by
  choose k hk using fun i=>rootPower_surjects d hd
    (chi (coroot I i i₀)) (htors _)
  have hc : coroot I i₀ i₀=0 := Subtype.ext (sub_self _)
  have hzero : rootPower d (k i₀)=0 := by rw [hk,hc,map_zero]
  have hgen (i : I) : chi (coroot I i i₀)=
      rootPower d (pairing I (classOf I k) (coroot I i i₀)) := by
    rw [pairing_coroot,map_sub,hzero,sub_zero,hk]
  refine ⟨classOf I k,?_⟩
  intro y
  rw [←coroot_expansion I i₀ y]
  simp only [map_sum,map_zsmul]
  simp_rw [hgen]

variable (e : Equiv.Perm I) (p : ℕ) [Fact p.Prime]
  (k : ℕ) (hk : 0<k) (b : Bool)
  (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "f" => characterEnd I e q
local notation "g" => cocharacterEnd I e q
local notation "m" => orderOf e

theorem characterValue_exhaustive (i₀ : I) (chi : Cocharacter I→+Additive Lˣ)
    (hfix : ∀y,chi (g y)=chi y) :
    ∃x,characterValue I e p k hk b L psi x=chi := by
  have hd : q^m-1≠0 := sub_ne_zero.mpr
    (by exact_mod_cast TypeARationalDiagonalR8.scalar_ne_one I e p k hk b)
  let z := (sourceComplex L p psi).comp chi
  have htors (y : Cocharacter I) : (q^m-1) • z y=0 := by
    change (q^m-1) • sourceComplex L p psi (chi y)=0
    rw [←map_zsmul,fixed_torsion g chi hfix m (q^m)
      (cocharacter_order_period I e q),map_zero]
  obtain ⟨a,ha⟩ := integral_logarithm I i₀ (q^m-1) hd z htors
  apply RationalLatticeSourceExhaustionR9.exists_point_of_logarithm
    (Character I) (Cocharacter I) (pairing I)
    ⟨pairing_injective I i₀,pairing_surjective I i₀⟩ f g m (q^m)
    (TypeARationalDiagonalR8.scalar_ne_one I e p k hk b)
    (character_order_period I e q) (pairing_adjoint I e q) L p psi
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b) chi hfix a
  intro y
  exact congrArg Additive.toMul (ha y)

theorem torusPoint_exhaustive (i₀ : I) (t : ProjectiveDiagonal I Lˣ)
    (ht : torusWord I e p k b L i₀ t=t) :
    ∃x,torusPoint I e p k hk b L psi i₀ x=t := by
  let chi := (projectiveEvaluation I Lˣ t).toAdd
  have he := congrArg (projectiveEvaluation I Lˣ) ht
  change (projectivePointsEquiv I Lˣ i₀)
    ((projectivePointsEquiv I Lˣ i₀).symm
      (Multiplicative.ofAdd (chi.comp g)))=Multiplicative.ofAdd chi at he
  rw [MulEquiv.apply_symm_apply] at he
  have hfix (y : Cocharacter I) : chi (g y)=chi y :=
    congrArg (fun h : Multiplicative (Cocharacter I→+Additive Lˣ)=>h.toAdd y) he
  obtain ⟨x,hx⟩ := characterValue_exhaustive I e p k hk b L psi i₀ chi hfix
  refine ⟨x,projectiveEvaluation_injective I Lˣ i₀ ?_⟩
  rw [torusPoint_evaluation,hx]
  rfl

def fixedTorusEquiv (i₀ : I) : Cokernel I e p k b ≃
    {t : ProjectiveDiagonal I Lˣ // torusWord I e p k b L i₀ t=t} :=
  Equiv.ofBijective
    (fun x=>⟨torusPoint I e p k hk b L psi i₀ x,
      torusPoint_fixed I e p k hk b L psi i₀ x⟩)
    ⟨fun _ _ h=>TypeALatticeSourceInjectivityR9.torusPoint_injective
      I e p k hk b L psi i₀ (congrArg Subtype.val h),by
      intro t
      obtain ⟨x,hx⟩ := torusPoint_exhaustive I e p k hk b L psi i₀ t.val t.property
      exact ⟨x,Subtype.ext hx⟩⟩

end Feit.TypeALatticePointExhaustionR9
