import Feit.TwistedFixedPairR28
import Feit.CanonicalCharacterIsotypicInputR31
import Feit.CanonicalIsotypicCharacterSumR31

/-! The original fixed-pair witnesses chosen simultaneously for all occurring
characters, with their literal total induced-character identity. The only new
source predicate is the separately scoped canonical character/component
correspondence. Finiteness, the upper direct sum and its trace sum are derived.
The normal induced representation and the normal restriction of the upper
induced representation are compared by actual induction equivalences. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TwistedTotalPairR31
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)

open TwistedFixedPairR28

set_option Elab.async false

universe u

private theorem occurrence_finite (N V : Type u) [Group N] [Finite N]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho0 : Representation ℂ N V)
    (hcanonical0 : CanonicalCharacterIsotypicInputR31.Input.{u, u}) :
    Finite {chi : Irr N // characterInnerProduct rho0.character (chi : N → ℂ) ≠ 0} := by
  obtain ⟨e0, _⟩ := hcanonical0 N V rho0
  letI : IsNoetherian (MonoidAlgebra ℂ N) rho0.asModule :=
    isNoetherian_of_tower ℂ (rho0.asModuleEquiv.isNoetherian_iff.mpr inferInstance)
  exact Finite.of_injective e0 e0.injective

private theorem component_sum {N A0 V0 ι : Type*}
    [Group N] [Finite N] [Group A0] [AddCommGroup V0] [Module ℂ V0]
    [FiniteDimensional ℂ V0] [Fintype ι]
    (T : Representation ℂ A0 V0) (j : N →* A0) (chars : ι → Irr N)
    (e : {chi : Irr N //
      characterInnerProduct (Representation.character (T.comp j)) (chi : N → ℂ) ≠ 0} ≃
      isotypicComponents (MonoidAlgebra ℂ N) (Representation.asModule (T.comp j)))
    (he : ∀ chi, (e chi).val =
      isotypicComponent (MonoidAlgebra ℂ N) (Representation.asModule (T.comp j))
        (Representation.asModule chi.val.realization.representation))
    (re : ι ≃ {chi : Irr N //
      characterInnerProduct (Representation.character (T.comp j)) (chi : N → ℂ) ≠ 0})
    (hre : ∀ i, (re i).val = chars i)
    (W0 : ι → Subrepresentation T)
    (hW0 : ∀ i x, x ∈ (W0 i).toSubmodule ↔
      (Representation.asModuleEquiv (T.comp j)).symm x ∈
        isotypicComponent (MonoidAlgebra ℂ N) (Representation.asModule (T.comp j))
          (Representation.asModule (chars i).realization.representation)) :
    T.character = fun a => ∑ i, (W0 i).toRepresentation.character a := by
  apply CanonicalIsotypicCharacterSumR31.character_sum_of_component_equiv T j
    (re.trans e) W0
  intro i x
  rw [Equiv.trans_apply, he, hre]
  exact hW0 i x

variable {A : Type u} {W Q K : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : K → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : K → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : K)
  (Xi : Representation ℂ
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)
    (Fin (dimension k) → ℂ))
  (hext : ∀ l : L, Xi
    (lowerHom (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 l) = rho k l)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)
local notation "XiP" => CyclicLiftLeviInflationExplicitR25.inflation
  (phi) P L U hLP hUP hdis hfactor hP hL hU Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (carrier (phi) P 1)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (carrier (phi) P 1)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : S →* Ambient (phi))
local notation "NormalInd" => Representation.ind P.subtype (Z)
local notation "Lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "Lhat" => CyclicLeviCharacterLineR28.lowerCharacter
  (phi) L (rho k) (source.irreducible k) Xi hext
local notation "proj" => (SemidirectProduct.rightHom : Ambient (phi) →* Subgroup.zpowers (phi))


local notation "Occ" => {chi : Irr (SkewFixedPoints.fixedSubgroup F) //
  Feit.characterInnerProduct (Representation.character (NormalInd)) (chi : S → ℂ) ≠ 0}

include hext in
private theorem normal_character :
    (Representation.character (NormalInduced)) = (NormalInd).character := by
  have hind := Representation.char_iso (FiniteIndexInductionEquiv.equiv P (Z))
  funext g
  have hj := congrFun (Representation.char_iso
    (CyclicLeviFieldInductionR28.inductionEquiv
      (phi) P L U hLP hUP hdis hfactor hP hL hU (rho k) Xi hext))
        (SemidirectProduct.inl g)
  change LinearMap.trace ℂ _ ((Induced) (SemidirectProduct.inl g)) =
    LinearMap.trace ℂ _ ((NormalInd) g)
  change LinearMap.trace ℂ _ ((Induced) (SemidirectProduct.inl g)) =
    LinearMap.trace ℂ _
      (CyclicLeviFieldInductionR28.extension
        (phi) P L U hLP hUP hdis hfactor hP hL hU (rho k) Xi hext
        (SemidirectProduct.inl g)) at hj
  rw [CyclicLeviFieldInductionR28.extension_inl] at hj
  exact hj.trans (congrFun hind g).symm

variable (hcanonical : CanonicalCharacterIsotypicInputR31.Input.{u, u})

include source hcanonical hext in
theorem total_pair :
    ∃ (inst : Fintype (Occ)), letI := inst;
    ∃ (Xhat : Occ → Irr (Ambient (phi)))
      (Wchi : Occ → Subrepresentation (Induced)),
      (∀ chi : Occ,
      (∀ g, (Xhat chi) (SemidirectProduct.inl g) = chi.val g) ∧
      (∀ a : Subgroup.zpowers (phi), ∀ g, chi.val (a.val g) = chi.val g) ∧
      (∀ x : IndSpace, x ∈ (Wchi chi).toSubmodule ↔
        (Representation.asModuleEquiv (NormalInduced)).symm x ∈
          isotypicComponent (MonoidAlgebra ℂ S) (Representation.asModule (NormalInduced))
            (Representation.asModule chi.val.realization.representation)) ∧
      (∀ a, Representation.character (k := ℂ) (V := (Wchi chi).toSubmodule) (Wchi chi).toRepresentation a =
        Feit.characterInnerProduct (NormalInd).character (chi.val : S → ℂ) * (Xhat chi) a) ∧
      ∀ coefficient : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (Lambda).field coefficient →
        FixesFieldInCyclotomicClosure chi.val.field coefficient →
        ∃ a : Subgroup.zpowers (phi) →* ℂˣ,
          (∀ h : carrier (phi) L 1, (coefficient ((Lhat).closureValue h) : ℂ) =
            (a (h : Ambient (phi)).right : ℂ) * (Lhat) h) ∧
          Irr.galoisConjugate hAmbient coefficient (Xhat chi) = (Xhat chi).twist (a.comp (proj)) ∧
          ∀ a' : Subgroup.zpowers (phi) →* ℂˣ,
            (∀ h : carrier (phi) L 1, (coefficient ((Lhat).closureValue h) : ℂ) =
              (a' (h : Ambient (phi)).right : ℂ) * (Lhat) h) → a' = a) ∧
      (∀ a, (Induced).character a =
        ∑ chi : Occ, Feit.characterInnerProduct (NormalInd).character
          (chi.val : S → ℂ) * Xhat chi a) := by
  classical
  letI : Finite (Occ) := occurrence_finite (S)
    (Representation.IndV (Subgroup.subtype P) (Z)) (NormalInd) hcanonical
  letI : Fintype (Occ) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  have hex := fun chi : Occ =>
    TwistedFixedPairR28.fixed_pair D F sigma gamma f hF hcomm hbij lift hprime hgraph
      P L U hLP hUP hdis hfactor hP hL hU dimension rho I BIdx relativeCoset hfixed
      source k Xi hext hAmbient chi.val chi.property
  choose Xhat Wchi h using hex
  refine ⟨Xhat, Wchi, h, ?_⟩
  have hn : (Representation.character (NormalInduced)) = (NormalInd).character :=
    normal_character (F := F) (sigma := sigma) (hcomm := hcomm) (hbij := hbij)
      (P := P) (L := L) (U := U) (hLP := hLP) (hUP := hUP) (hdis := hdis)
      (hfactor := hfactor) (hP := hP) (hL := hL) (hU := hU)
      (dimension := dimension) (rho := rho) (k := k) (Xi := Xi) (hext := hext)
  obtain ⟨e, he⟩ := hcanonical (S) _ (NormalInduced)
  let re : Occ ≃ {chi : Irr (SkewFixedPoints.fixedSubgroup F) //
      Feit.characterInnerProduct (Representation.character (NormalInduced)) (chi : S → ℂ) ≠ 0} :=
    Equiv.subtypeEquivRight (fun chi => by rw [hn])
  have hsum := component_sum
    (Induced) (SemidirectProduct.inl : S →* Ambient (phi))
    (fun chi : Occ => chi.val) e he re (fun _ => rfl) Wchi
    (fun chi x => (h chi).2.2.1 x)
  intro a
  calc
    (Induced).character a = ∑ chi : Occ, (Wchi chi).toRepresentation.character a :=
      congrFun hsum a
    _ = _ := Finset.sum_congr rfl (fun chi _ => (h chi).2.2.2.1 a)

end Feit.TwistedTotalPairR31
