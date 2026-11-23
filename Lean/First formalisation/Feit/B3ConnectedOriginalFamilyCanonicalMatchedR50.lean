import Feit.B3ConnectedOriginalPrincipalMatchedR50
import Feit.B3ConnectedOriginalResidualMatchedR50
import Feit.B3ConnectedOriginalFamilyR50
import Feit.B3ConnectedOriginalJordanR50
import Feit.B3ConnectedOriginalResidualHCBindingR50
import Feit.B3ConnectedOriginalBorelGeometryR50

/-! The SAME original connected B3 family is dispatched through its ten
principal and two residual labels. The family and irreducible restrictions
are constructed by the actual index-two/Spin consumers. Each branch then
constructs its own matched realization on the full automorphism group.
No matched pair or SO7 upper is a source input.

The canonical Jordan family is indexed independently of the HC-compatible
family. Only membership in the same rational series supplies a canonical
label for each HC character. Rationality and positive-field fixation hold
for every canonical label, and are transported across that character equality.
No equality between the two Jordan correspondences is required.

The rank-two Z/alpha and fixing-field returns below are INTERMEDIATE native
outputs of OddOrthogonalHCUpperR34.nontoral_from_original for the original
unipotent SO5 character. They are not registered background assumptions.
The separate original application supplies these via that exact theorem,
then the epsilon/piL trace and compatible-Jordan occurrence dictionary.
The rejected Frobenius shortcut on the twisted Levi character is not used.
The literal Borel torus and negative-root entries derive its supplement,
properness and all-field stability through the actual geometric consumer.
Original Jordan, HL, matrix, cover and natural actor applications remain explicit. This dispatcher does not construct those source inputs. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50
open Representation StandardMatrixProductCornerR2
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 B3ConnectedOriginalPrincipalModelR50
open B3ConnectedOriginalHeckeDescentR50 CoxeterHeckePresentationR2
open HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

variable {D N H Param : Type} [Group D] [Fintype D] [Group N] [Finite N]
  [Group H] [Fintype H]
  (Borel : Subgroup D) (betaB : Borel →* ℂˣ)
  (hbetaQ : ∀ b, ∃ c : ℚ, (betaB b : ℂ) = (c : ℂ))
  (Kcoeff : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype Borel := Fintype.ofFinite Borel
local instance fieldAdd : AddCommGroup (fieldSpace Borel betaB hbetaQ Kcoeff) :=
  Submodule.addCommGroup (Representation.coindV Borel.subtype (fieldLine Borel betaB hbetaQ Kcoeff))
local instance fieldModule : Module Kcoeff (fieldSpace Borel betaB hbetaQ Kcoeff) :=
  Submodule.module (Representation.coindV Borel.subtype (fieldLine Borel betaB hbetaQ Kcoeff))
local instance originalAdd : AddCommGroup (Space Borel betaB) :=
  Submodule.addCommGroup (Representation.coindV Borel.subtype (linearCharacterRepresentation betaB))
local instance originalModule : Module ℂ (Space Borel betaB) :=
  Submodule.module (Representation.coindV Borel.subtype (linearCharacterRepresentation betaB))

variable (CM : CoxeterMatrix (Fin 1 ⊕ Fin 2)) (qParam : ℚ)
  (hCMleft : ∀ i j : Fin 1, CM (Sum.inl i) (Sum.inl j) = sourceBMatrix 1 i j)
  (hCMright : ∀ i j : Fin 2, CM (Sum.inr i) (Sum.inr j) = sourceBMatrix 2 i j)
  (hCMcross : ∀ (i : Fin 1) (j : Fin 2), CM (Sum.inl i) (Sum.inr j) = 2)
  (TK : (Fin 1 ⊕ Fin 2) → IntertwiningMap
    (fieldInduction Borel betaB hbetaQ Kcoeff) (fieldInduction Borel betaB hbetaQ Kcoeff))
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ CM
      (fun _ => algebraMap Kcoeff ℂ (algebraMap ℚ Kcoeff qParam)) ≃ₐ[ℂ]
    IntertwiningMap (original Borel betaB) (original Borel betaB))
  (Avg : (Fin 1 ⊕ Fin 2) → Subgroup D)
  (rep : (Fin 1 ⊕ Fin 2) → D) (coeff : (Fin 1 ⊕ Fin 2) → Kcoeff)
  (hCoeffAvg : ∀ i (f : fieldSpace Borel betaB hbetaQ Kcoeff),
    (TK i f).val = coeff i • theta (K := Kcoeff) (Avg i) (rep i) f.val)
  (hComplexAvg : ∀ i (f : Space Borel betaB),
    (Phi (generator ℂ CM (fun _ => algebraMap Kcoeff ℂ (algebraMap ℚ Kcoeff qParam)) i) f).val =
      algebraMap Kcoeff ℂ (coeff i) • theta (K := ℂ) (Avg i) (rep i) f.val)
  (phi : MulAut D) (hBorel : Borel.map phi.toMonoidHom = Borel)
  (hbetaField : ∀ b : Borel, betaB (subgroupEquiv phi Borel Borel hBorel b) = betaB b)
  (hAvg : ∀ i, (Avg i).map phi.toMonoidHom = Avg i)
  (hRep : ∀ i, phi (rep i) = rep i)

open Matrix FiniteFieldFixedMatricesR3 CyclicAutomorphismAmbient
open OddSymplecticTwoPlaneR34 OddSymplecticTorusR34
open B3ConnectedOriginalResidualReturnR50 B3ConnectedOriginalSeriesR50
open E6LiteralNormalRestrictionR44 (embedded)
open CentralInflationGeometryR11 (innerMap innerSubgroup)
open scoped MatrixGroups

variable {G4 C F k Lbar E I : Type*} [Group G4] [CommGroup C]
  [Field F] [Finite F] [Field k] [Finite k] [Field Lbar]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F Lbar] [Algebra.IsAlgebraic F Lbar] [IsAlgClosed Lbar]
  [Field E] [Finite E] [Algebra k E] [Fintype I] [DecidableEq I]

include hCMleft hCMright hCMcross hCoeffAvg hComplexAvg hBorel hbetaField hAvg hRep in
theorem original_family_matched
    (hBasis : TypeBBasisInput.{0}) (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (hqParam : 0 < qParam) (hKcoeff : Kcoeff = ⊥)
    (ek : k →+* Lbar) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (p0 p1 : I) (hne : p1 ≠ p0)
    (rho : G4 →* GL (Fin 2 × I) k) (hrho : Function.Injective rho) (pi4 : G4 →* D)
    (first : SL(2, k) →* G4) (simultaneous : GL (Fin 2) k →* G4)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × I) (Fin 2 × I) k) = firstMatrix p0 M)
    (hsim : ∀ A, (rho (simultaneous A) : Matrix (Fin 2 × I) (Fin 2 × I) k) = sameMatrix A)
    (hker : ∀ g, pi4 g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × I) c)
    (torus : C →* GL (Fin 2) k)
    (htoruscoord : ∀ z, ∃ a b : k, (torus z : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a])
    (hcases : (∃ es : (kˣ × kˣ) ≃* C,
        ∀ a b, GeneralLinearGroup.det (torus (es (a, b))) = a * b) ∨
      (∃ en : Eˣ ≃* C,
        ∀ z, GeneralLinearGroup.det (torus (en z)) = Units.map (Algebra.norm k (S := E)) z))
    (spinor : D →* SquareClasses k)
    (hspinor : ∀ A, spinor (pi4 (simultaneous A)) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det A))
    (hfirstS : ∀ A, spinor (pi4 (first A)) = 1)
    (hnonabelian : ∃ a b : spinor.ker, a * b ≠ b * a)
    (hphi : orderOf phi = f) (tauC : MulAut C)
    (heFirst : ∀ A, phi (pi4 (first A)) = pi4 (first
      (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom A)))
    (heSim : ∀ A, phi (pi4 (simultaneous A)) = pi4 (simultaneous
      (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom A)))
    (heTorus : ∀ z, GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom (torus z) = torus (tauC z))
    (epsilonQ : D ⧸ spinor.ker →* ℂˣ)
    (hindex : Nat.card (D ⧸ spinor.ker) = 2) (hepsilonQ : epsilonQ ≠ 1)
    (J : Bool → Label → Irr D) (hJ : Function.Injective (J false))
    (classOf : Irr D → Param) (parameters : Bool → Param)
    (hclass : ∀ b i, classOf (J b i) = parameters b)
    (hparam : parameters false ≠ parameters true)
    (htwist : ∀ i, (J false i).twist (epsilonQ.comp (QuotientGroup.mk' spinor.ker)) = J true i)
    (piN : N →* spinor.ker) (hpiN : Function.Surjective piN)
    (ZN : Subgroup N) (hZN : ZN ≤ piN.ker)
    (EN : Set (Irr N))
    (hsource : ∀ chi : Irr N, chi ∈ EN ↔
      ∃ i : Label, Irr.LiesAbove (spinor.ker.subtype.comp piN) chi (J false i))
    [(embedded (Subgroup.zpowers phi).subtype spinor.ker).Normal]
    (block : GL (Fin 3) k →* D)
    (hblockSpinor : ∀ g, spinor (block g) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
    (hTB : OddOrthogonalSpinorTorusR34.torus block ≤ Borel)
    (pChar : ℕ) [CharP k pChar] (hpChar : Odd pChar)
    (negativeRoot : Multiplicative k →* D) (entry : D → k)
    (hBentry : ∀ b ∈ Borel, entry b = 0)
    (hrootentry : entry (negativeRoot (Multiplicative.ofAdd (1 : k))) = 1)
    (act : Ambient phi ≃* (⊤ : Subgroup (MulAut N)))
    (hS : (embedded (Subgroup.zpowers phi).subtype spinor.ker).map act.toMonoidHom =
      innerSubgroup (⊤ : Subgroup (MulAut N)) (fun n => Subgroup.mem_top (MulAut.conj n)))
    (hinner : ∀ n : N,
      act.symm (innerMap (⊤ : Subgroup (MulAut N)) (fun n => Subgroup.mem_top (MulAut.conj n)) n) =
        SemidirectProduct.inl ((piN n : spinor.ker) : D))
    (hPrincipal : ∀ i : Fin 2 × Fin 5, ∃ map : IntertwiningMap
      (J false (principalLabel i)).realization.representation (original Borel betaB), map ≠ 0)
    (P L U : Subgroup D) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : D) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (piL : L →* H) (psi : MulAut H)
    (hpiL : ∀ l, piL (CyclicLiftInflatedSourceR14.lowerAction
      phi L 1 hL (Subgroup.one_mem _) l) = psi (piL l))
    (horder : orderOf psi = orderOf phi)
    (Z : Fin 2 → Irr (Ambient psi)) (tau : Fin 2 → Irr H)
    (hZn : ∀ i h, Z i (SemidirectProduct.inl h) = tau i h)
    (epsilonL : L →* ℂˣ)
    (hepsilonL : ∀ l, epsilonL (CyclicLiftInflatedSourceR14.lowerAction
      phi L 1 hL (Subgroup.one_mem _) l) = epsilonL l)
    (hratL : ∀ l, ∃ c : ℚ, (epsilonL l : ℂ) = (c : ℂ))
    (Tdual CanonicalLabel : Type) [Group Tdual] (sdual : Tdual) (hsdual : orderOf sdual = 2)
    (JD : B3ConnectedOriginalJordanR50.Source (I := CanonicalLabel) sdual phi)
    (hJDocc : ∀ i : Label, ∃ c : CanonicalLabel, JD.character c = J false i)
    (tD : D) (htD : tD ^ 2 = 1) (hneD : tD ≠ 1)
    (hHC : ∀ i, characterInnerProduct (J false (cuspidalLabel i) : D → ℂ)
      (inducedCharacterFunction P (fun p =>
        (epsilonL (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p) : ℂ) *
          tau i (piL (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p)))) = 1)
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    (alpha : Fin 2 → cyclotomicClosureˣ)
    (hchoice : ∀ i, alpha i = 1 ∨ ((alpha i : cyclotomicClosure) : ℂ) ^ f = -1)
    (hreturns : ∀ i (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
      FixesFieldInCyclotomicClosure (cyclotomicField 4) sigma →
      ∃ nu : Ambient psi ⧸ normal psi →* ℂˣ,
        Irr.galoisConjugate (hBrauer (Ambient psi)) sigma (Z i) =
          (Z i).twist (nu.comp (QuotientGroup.mk' (normal psi))) ∧
        nu (generator psi) = CyclotomicKummerCocycle.complexRatio (alpha i) sigma) :
    ∃ theta : Label → OrdinaryIrreducibleCharacter N,
      (∀ i n, (theta i).character n = J false i (piN n)) ∧
      Function.Injective (fun i => Irr.ofOrdinary (theta i)) ∧
      EN = Set.range (fun i => Irr.ofOrdinary (theta i)) ∧
      Nat.card EN = 12 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (principalLabel i)))) = 10 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (cuspidalLabel i)))) = 2 ∧
      (∀ chi : Irr N, chi ∈ EN → ∀ z, z ∈ ZN → chi z = chi 1) ∧
      ∀ chi : Irr N, chi ∈ EN →
        ∃ i : Label, chi = Irr.ofOrdinary (theta i) ∧
          ∃ Q : CyclotomicMatchedPairRealization N chi.realization (⊤ : Subgroup (MulAut N)),
            Q.pair.alpha.field = (match i.2 with
              | none => cyclotomicField 4
              | some _ => ⊥) ∧ Q.pair.alpha.degree = 1 := by
  classical
  have hBall := B3ConnectedOriginalBorelGeometryR50.original_borel_all_field_powers
    Borel phi hBorel
  have hcover := B3ConnectedOriginalBorelGeometryR50.original_borel_cover
    block spinor hblockSpinor Borel hTB
  have hproper := B3ConnectedOriginalBorelGeometryR50.original_borel_proper
    spinor Borel pChar hpChar negativeRoot entry hBentry hrootentry
  obtain ⟨theta, ht, hi, hEN, h12, h10, h2, hcentral⟩ :=
    B3ConnectedOriginalFamilyR50.original_family_twelve spinor.ker epsilonQ hindex hepsilonQ
      J hJ classOf parameters hclass hparam htwist piN hpiN ZN hZN EN hsource
  obtain ⟨rhoS, hrestrict, _⟩ := B3ConnectedOriginalSeriesR50.original_restrictions
    spinor.ker epsilonQ hindex hepsilonQ J hJ classOf parameters hclass hparam htwist
  refine ⟨theta, ht, hi, hEN, h12, h10, h2, hcentral, ?_⟩
  intro chi hchi
  obtain ⟨i, hiChi⟩ := (show chi ∈ Set.range (fun i => Irr.ofOrdinary (theta i)) from hEN ▸ hchi)
  have hchiTrace (n : N) : chi.realization.character n = J false i (piN n) := by
    rw [Irr.realization_character, ← hiChi]
    exact ht i n
  refine ⟨i, hiChi.symm, ?_⟩
  rcases label_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨map, hmap⟩ := hPrincipal j
    have hr (s : spinor.ker) :
        (J false (principalLabel j)).realization.character (s : D) = (rhoS (principalLabel j)).character s :=
      (congrFun (J false (principalLabel j)).realization_character (s : D)).trans
        (congrFun (hrestrict (principalLabel j)) s).symm
    have hn (n : N) : (J false (principalLabel j)).realization.character
        ((spinor.ker.subtype.comp piN) n) = chi.realization.character n :=
      (congrFun (J false (principalLabel j)).realization_character (piN n)).trans (hchiTrace n).symm
    obtain ⟨Q, hQ, hdegree⟩ := B3ConnectedOriginalPrincipalMatchedR50.original_principal_matched
      Borel betaB hbetaQ Kcoeff CM qParam hCMleft hCMright hCMcross TK Phi Avg rep coeff
      hCoeffAvg hComplexAvg phi hBorel hbetaField hAvg hRep hBasis hAbsolute hqParam hKcoeff
      (J false (principalLabel j)).realization map hmap spinor.ker hBall hcover hproper
      (rhoS (principalLabel j)) hr ⊤ (fun n => Subgroup.mem_top (MulAut.conj n)) act hS
      (spinor.ker.subtype.comp piN) hinner chi.realization hn
      (hBrauer _) (hBrauer _) (fun A => hBrauer A) (fun A => hBrauer A)
    exact ⟨Q, hQ, hdegree⟩
  · have hr (s : spinor.ker) : J false (cuspidalLabel j) s = Irr.ofOrdinary (rhoS (cuspidalLabel j)) s :=
      (congrFun (hrestrict (cuspidalLabel j)) s).symm
    obtain ⟨c, hc⟩ := hJDocc (cuspidalLabel j)
    obtain ⟨Q, hQ, hdegree⟩ := B3ConnectedOriginalResidualMatchedR50.original_residual_matched
      ek f hf hcard h2k p0 p1 hne rho hrho pi4 first simultaneous hfirst hsim hker
      torus htoruscoord hcases spinor hspinor hfirstS hnonabelian phi hphi tauC heFirst heSim heTorus
      ⊤ (fun n => Subgroup.mem_top (MulAut.conj n)) act hS
      (spinor.ker.subtype.comp piN) hinner (J false (cuspidalLabel j))
      (Irr.ofOrdinary (rhoS (cuspidalLabel j))) hr chi.realization (fun n => (hchiTrace n).symm)
      (hBrauer _) (fun A => hBrauer A) (hBrauer _) (fun A => hBrauer A)
      P L U hLP hUP hdis hfactor hP hL hU piL psi hpiL horder (Z j) epsilonL hepsilonL hratL
      (by
        simpa only [hc] using
          B3ConnectedOriginalJordanR50.original_positive_field_fixed sdual phi JD c)
      (by
        simpa only [hc] using
          B3ConnectedOriginalJordanR50.original_field_eq_bot sdual phi JD hsdual tD htD hneD c)
      (B3ConnectedOriginalResidualHCBindingR50.original_HC_multiplicity
        P L U hLP hUP hdis hfactor piL psi (Z j) (tau j) (hZn j) epsilonL
        (J false (cuspidalLabel j)) (hHC j))
      (hBrauer _) (alpha j) (hchoice j) (hreturns j)
    exact ⟨Q, hQ, hdegree⟩

set_option pp.maxSteps 20000 in
#check Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50.original_family_matched
end Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50
