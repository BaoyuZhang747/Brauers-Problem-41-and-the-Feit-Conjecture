import Feit.EvenDOriginalA2UnitVirtualR48
import Feit.EvenDOriginalCommonBranchR46

/-! Connect the actual original A2 unit-coefficient projector construction
with the common-branch consumer. The same original upper/lower total traces,
torus parameters and coefficients construct the virtual and pairing internally.
The ordinary signed DL identity and uniform conjugation/series transport remain
precise source inputs; no virtual or pairing outcome is assumed. Both signs of the unit coefficient are included. The middle
multiplicity-two label is deliberately outside this coefficient-one theorem. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalA2UnitBranchR48
open VirtualFiberProduct F4EqualVirtualProjectorR35 IsotypicStabilizerTraceR2

variable {S B GU CohLower : Type} [Group S] [Group B] [Group GU] [Group CohLower]
  [Finite S] [Finite B] [Finite GU] [Finite CohLower]
  (a : B →* MulAut S) (M0 : Subgroup S) (b : B →* MulAut M0)
  (hab : ∀ z m, (b z m : S)=a z m)
  (TU : Subgroup GU) (TL : Subgroup CohLower) (etaU : Irr TU) (etaL : Irr TL)
  (jU : S ⋊[a] B →* stabilizer TU etaU)
  (jL : M0 ⋊[b] B →* stabilizer TL etaL)
  (omegaU : VirtualCharacter GU) (omegaL : VirtualCharacter CohLower)

local instance : Fintype TU := Fintype.ofFinite _
local instance : Fintype TL := Fintype.ofFinite _
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (M0 ⋊[b] B) :=
  Finite.of_equiv (M0 × B) SemidirectProduct.equivProd.symm

local notation "U" => projected TU etaU jU omegaU
local notation "W" => projected TL etaL jL omegaL
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M0 b hab
local notation "betaN" => EvenDOriginalVirtualMatchedR44.lowerCharacter a M0 b hab

/-- Original unit-coefficient projected traces fill the SAME common branch. -/
theorem original_unit_coefficient_branch
    (hdegreeU : etaU.degree=1) (hdegreeL : etaL.degree=1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M0)
    (htraceU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)=
        VirtualCharacter.character RU n)
    (htraceL : ∀ m : M0, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl m)) * t)=
        VirtualCharacter.character RL m)
    (chi : Irr S) (beta : Irr M0) (epsilon m : ℤ) (hepsilon : epsilon*epsilon=1) (hm : m*m=1)
    (hupper : RU chi=epsilon*m) (hlower : RL beta=m)
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g=(z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g=(z : ℂ))
    (hetaU : etaU.field ≤ beta.field) (hetaL : etaL.field ≤ beta.field)
    (hchi : ∀ z g, chi (a z g)=chi g)
    (H : Subgroup (EvenDOriginalBranchEmbeddingR46.fullAmbient chi))
    (Mcommon : Subgroup S) (c : S)
    (hConj : M0.map (MulAut.conj c).toMonoidHom=Mcommon)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)
    (hLH : (L).map (EvenDOriginalBranchEmbeddingR46.embedding a chi hchi c) ≤ H)
    (R0 : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (E0 : Set (Irr M0)) (hBeta : beta ∈ E0) (s0 : ℕ)
    (hOriginal : ∀ g, chi g=((-1 : cyclotomicClosure)^s0 * R0 beta.closureValue g : ℂ))
    (R : (Mcommon → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (E : Set (Irr Mcommon)) (s : ℕ)
    (hSign : (-1 : cyclotomicClosure)^s0=(-1 : cyclotomicClosure)^s)
    (hSeries : ∀ theta : Irr M0, theta ∈ E0 →
      VirtualFiberProduct.pullbackIrr
        (EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 Mcommon c hConj).symm theta ∈ E)
    (hCovariance : ∀ theta : Irr M0, theta ∈ E0 → ∀ g : S,
      R (fun m => theta.closureValue
        ((EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 Mcommon c hConj).symm m)) g=
      R0 theta.closureValue (c⁻¹*g*c)) :
    ∃ P : EvenDOriginalCommonBranchR46.Branch chi H Mcommon R E s B,
      EvenDOriginalCommonBranchR46.lower chi H Mcommon R E s P=
        (L).map (EvenDOriginalBranchEmbeddingR46.embedding a chi hchi c) := by
  obtain ⟨v,hv,hp⟩ := EvenDOriginalA2UnitVirtualR48.exists_original_unit_virtual
    a M0 b hab TU TL etaU etaL jU jL omegaU omegaL hdegreeU hdegreeL RU RL
    htraceU htraceL chi beta epsilon m hepsilon hm hupper hlower hintsU hintsL hetaU hetaL
  let P : EvenDOriginalCommonBranchR46.Branch chi H Mcommon R E s B := {
    a:=a, M0:=M0, b:=b, hab:=hab, hchi:=hchi, c:=c, hConj:=hConj,
    houter:=houter, hLH:=hLH, R0:=R0, E0:=E0, theta0:=beta, hTheta:=hBeta,
    s0:=s0, hSign:=hSign, hSeries:=hSeries, hCovariance:=hCovariance,
    hOriginal:=hOriginal, virtual:=v, values:=hv, pairing:=hp }
  exact ⟨P,rfl⟩

end Feit.EvenDOriginalA2UnitBranchR48
