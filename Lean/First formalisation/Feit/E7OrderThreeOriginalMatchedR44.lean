import Feit.E7RationalOriginalCoverR44
import Feit.E7OrderThreeOriginalJordanR44
import Feit.E7OrderThreeTwistedSeriesR43

/-! The full original all33 matched-pair union in exc:e7-order-three.
The SAME parent chi selected by the checked restriction/inflation census
supplies the canonical Jordan fields and exact original diagonal construction.
The subgroup-of equivalence transports its literal restriction only once.
No parent relation, RawCarrier, extension or desired full-actor pair is input.
Original group/actor, Jordan and fixed-CE source dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderThreeOriginalMatchedR44
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44 E7OrderThreeOriginalJordanR44
open scoped BigOperators

abbrev OriginalA {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :=
  LangCarrierGeometryR11.Ambient sigma r hr
abbrev OriginalD {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :=
  LangCarrierGeometryR11.normal sigma r hr
abbrev OriginalS {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :=
  E7DiagonalE6DerivedR44.derived sigma r hr
abbrev OriginalS0 {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :=
  (OriginalS sigma r hr).subgroupOf (OriginalD sigma r hr)

def originalField {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :
    OriginalA sigma r hr := SemidirectProduct.inr
      (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

def originalAutomorphism {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :
    MulAut (OriginalD sigma r hr) := MulAut.conjNormal (originalField sigma r hr)

theorem derived_le_normal {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :
    OriginalS sigma r hr ≤ OriginalD sigma r hr := by
  rintro _ ⟨x, _hx, rfl⟩
  change (SemidirectProduct.inl x : OriginalA sigma r hr).right = 1
  rfl

def derivedEquiv {X : Type} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r) :
    OriginalS0 sigma r hr ≃* OriginalS sigma r hr :=
  Subgroup.subgroupOfEquivOfLe (derived_le_normal sigma r hr)

instance derivedInNormalNormal {X : Type} [Group X] (sigma : X →* X) (r : ℕ)
    (hr : 0 < r) [(OriginalS sigma r hr).Normal] : (OriginalS0 sigma r hr).Normal := by
  change ((OriginalS sigma r hr).comap (OriginalD sigma r hr).subtype).Normal
  infer_instance

def coverInto {X N : Type} [Group X] [Group N] (sigma : X →* X) (r : ℕ) (hr : 0 < r)
    (coverN : UniversalPerfectCentralCover N (OriginalS sigma r hr)) :
    N →* OriginalS0 sigma r hr :=
  (derivedEquiv sigma r hr).symm.toMonoidHom.comp coverN.projection

theorem coverInto_surjective {X N : Type} [Group X] [Group N]
    (sigma : X →* X) (r : ℕ) (hr : 0 < r)
    (coverN : UniversalPerfectCentralCover N (OriginalS sigma r hr)) :
    Function.Surjective (coverInto sigma r hr coverN) :=
  (derivedEquiv sigma r hr).symm.surjective.comp coverN.surjective

theorem center_le_coverInto_kernel {X N : Type} [Group X] [Group N]
    (sigma : X →* X) (r : ℕ) (hr : 0 < r)
    (coverN : UniversalPerfectCentralCover N (OriginalS sigma r hr))
    (hS : Subgroup.center (OriginalS sigma r hr) = ⊥) :
    Subgroup.center N ≤ (coverInto sigma r hr coverN).ker := by
  intro x hx
  rw [coverN.center_eq_projection_kernel hS] at hx
  change (derivedEquiv sigma r hr).symm (coverN.projection x) = 1
  rw [MonoidHom.mem_ker.mp hx, map_one]

variable {F E X N : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] [Group N] [Finite N]
  (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) [CharP F p]
  (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2)
  (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
  (C : Subgroup X) (iota : Levi F →* C) (hiota : Function.Injective iota)
  (hprime : ∀ x : Levi F, sigma (iota x : X) = iota x)
  (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (T0 : Subgroup X) [IsMulCommutative T0] (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (thetaT : MulAut T0) (htheta : ∀ t : T0, (thetaT t : X) = sigma (t : X))
  (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range = ⊤)
  [Group.IsPerfect ↥(C ⊓ fixed sigma r : Subgroup X)]
  (hLang : ∀ n : C, ∃ b : C, (b : X)⁻¹ * sigma^[r] (b : X) = (n : X)⁻¹)
  (horder : orderOf (automorphism sigma r hr) = r)
  (a m : ℕ) (hrange : r = 2 ^ a * m) (hm : Odd m)


include hp hp5 hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm in
theorem original_all33_matched
    [(OriginalS sigma r hr).Normal]
    (hnonabelian : ¬ IsMulCommutative (OriginalS sigma r hr))
    (hsplit : (OriginalD sigma r hr).IsComplement' (Subgroup.zpowers (originalField sigma r hr)))
    {Ddual Vsrc W : Type} [Group Ddual] [Group W] [Fintype W]
    (s : Ddual) (hs : orderOf s = 3)
    (factorDegrees : Labels → ℕ × ℕ)
    (J : F4IsolatedJordanAdapterR34.JordanSource s (originalAutomorphism sigma r hr)
      3 factorDegrees)
    (n : Ddual) (hn : n * s * n⁻¹ = s⁻¹)
    (unipotent : Labels → Irr (Subgroup.centralizer ({s} : Set Ddual)))
    (hunipotentRat : ∀ i x, ∃ q : ℚ, unipotent i x = (q : ℂ))
    (cover : Vsrc → Subgroup.centralizer ({s} : Set Ddual))
    (hres : Function.Injective (fun i => fun x => unipotent i (cover x)))
    (rhoW : Labels → Irr W) (R : W → Vsrc → ℂ) (scale : Labels → ℂ) (z : W)
    (hformula : ∀ i x, unipotent i (cover x) =
      scale i * ∑ w : W, rhoW i (w * z) * R w x)
    (wop : W) (hwop : Commute wop z) (opposition field : Vsrc → Vsrc)
    (hopposition : ∀ i x,
      unipotent (J.conjugationLabel s⁻¹ n i) (cover x) = unipotent i (cover (opposition x)))
    (hoppositionR : ∀ w x, R w (opposition x) = R (wop * w * wop⁻¹) x)
    (hfield : ∀ i x, unipotent (J.fieldLabel i) (cover x) = unipotent i (cover (field x)))
    (hfieldR : ∀ w x, R w (field x) = R w x)
    (hcoefficient : ∀ tau i x,
      unipotent (J.coefficientLabel tau i) x = tau (unipotent i x))
    (hidentity : ∀ i, J.conjugationLabel s 1 i = i)
    (hchoice : ∀ t w v, w * s * w⁻¹ = t → v * s * v⁻¹ = t →
      J.conjugationLabel t w = J.conjugationLabel t v)
    (power : ℕ) (hpower : power.Coprime 3) (hparameter : J.fieldParameter = s ^ power)
    (series : Ddual → Set (Irr (OriginalD sigma r hr))) (labelsD : Labels ≃ series s)
    (hcharacters : ∀ i, (labelsD i).val = J.character s i)
    (zdual : Ddual) (hzdual : orderOf zdual = 2) (hzcentral : zdual ∈ Subgroup.center Ddual)
    (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (series t) (series u))
    (epsilon : OriginalD sigma r hr ⧸ OriginalS0 sigma r hr →* ℂˣ)
    (hindex : Nat.card (OriginalD sigma r hr ⧸ OriginalS0 sigma r hr) = 2)
    (hne : epsilon ≠ 1)
    (htwist : ∀ chi ∈ series s,
      chi.twist (epsilon.comp (QuotientGroup.mk' (OriginalS0 sigma r hr))) ∈ series (zdual * s))
    (coverN : UniversalPerfectCentralCover N (OriginalS sigma r hr))
    (hS : Subgroup.center (OriginalS sigma r hr) = ⊥)
    (EN : Set (Irr N)) (labelsN : Labels ≃ EN)
    (hSFTV : ∀ chi ∈ series s, ∀ theta : Irr N,
      Irr.LiesAbove ((OriginalS0 sigma r hr).subtype.comp (coverInto sigma r hr coverN))
        theta chi → theta ∈ EN)
    (Kchar : IntermediateField ℚ ℂ) [NumberField Kchar]
    (hA : BrauerRealisationInput (OriginalA sigma r hr))
    (hD : BrauerRealisationInput (OriginalD sigma r hr))
    (hB : BrauerRealisationInput (overgroup (OriginalD sigma r hr)
      (originalField sigma r hr) (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput (OriginalD sigma r hr))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (OriginalD sigma r hr) (residue ell hell) Kchar (series s))
    (hcentralizer : Subgroup.centralizer (OriginalS sigma r hr : Set (OriginalA sigma r hr)) = ⊥)
    (hfull : Function.Surjective (conjugationAction (OriginalS sigma r hr))) :
    Nat.card EN = 33 ∧
      ∀ theta : EN,
        (∀ x : N, x ∈ Subgroup.center N → theta.val x = theta.val 1) ∧
        ∃ Q : CyclotomicMatchedPairRealization N theta.val.realization
            theta.val.realization.automorphismStabilizer,
          Q.pair.alpha.field = cyclotomicField (24 * p) := by
  classical
  have hf := original_series_fields s hs (originalAutomorphism sigma r hr)
    factorDegrees J n hn unipotent hunipotentRat cover hres rhoW R scale z hformula
    wop hwop opposition field hopposition hoppositionR hfield hfieldR hcoefficient
    hidentity hchoice power hpower hparameter (series s) labelsD hcharacters
  obtain ⟨hcard, lift, htrace, hcentralN⟩ :=
    E7OrderThreeTwistedSeriesR43.original_all33 s zdual hs hzdual hzcentral series
      hpartition (OriginalS0 sigma r hr) epsilon hindex hne htwist
      (coverInto sigma r hr coverN) (coverInto_surjective sigma r hr coverN)
      (coverInto sigma r hr coverN).ker rfl EN labelsD labelsN hSFTV
  have hseriesStable (g : OriginalA sigma r hr) (psi : Irr (OriginalD sigma r hr))
      (hpsi : psi ∈ series s) : Irr.automorphism (MulAut.conjNormal g) psi ∈ series s := by
    have hinv := E7RationalParentInvarianceR43.ambient_fixed (OriginalD sigma r hr)
      (originalField sigma r hr) hsplit psi (hf.2 ⟨psi,hpsi⟩).2
    rw [(Irr.automorphism_eq_self_iff _ psi).mpr (hinv g)]
    exact hpsi
  refine ⟨hcard, ?_⟩
  intro theta
  refine ⟨fun x hx => hcentralN theta x (center_le_coverInto_kernel sigma r hr coverN hS hx), ?_⟩
  obtain ⟨chi, rfl⟩ := lift.surjective theta
  obtain ⟨rho0, hrho, hlift⟩ := htrace chi
  let e := derivedEquiv sigma r hr
  let rho : Irr (OriginalS sigma r hr) :=
    Irr.ofOrdinary (rho0.pullback e.symm.toMonoidHom e.symm.surjective)
  have hrestrict (x : OriginalS sigma r hr) (hx : x.val ∈ OriginalD sigma r hr) :
      chi.val ⟨x.val,hx⟩ = rho x := by
    change chi.val ⟨x.val,hx⟩ = rho0.character (e.symm x)
    have he : (OriginalS0 sigma r hr).subtype (e.symm x) =
        (⟨x.val,hx⟩ : OriginalD sigma r hr) := rfl
    calc
      chi.val ⟨x.val,hx⟩ = chi.val ((OriginalS0 sigma r hr).subtype (e.symm x)) :=
        congrArg (fun y : OriginalD sigma r hr => chi.val y) he.symm
      _ = rho0.character (e.symm x) := (congrFun hrho (e.symm x)).symm
  have hchar : ∀ u, (lift chi).val.realization.character u = rho (coverN.projection u) := by
    intro u
    rw [(lift chi).val.realization_character]
    calc
      (lift chi).val u = (Irr.ofOrdinary
          (rho0.pullback (coverInto sigma r hr coverN)
            (coverInto_surjective sigma r hr coverN))) u :=
        congrArg (fun psi : Irr N => psi u) hlift
      _ = rho (coverN.projection u) := rfl
  -- A singleton index packages this SAME stable series for the existing
  -- source interface. The 33 character labels and their census stay unchanged.
  have hsingle : ∀ i j : Unit, ∀ psi : Irr (OriginalD sigma r hr),
      psi ∈ series s → psi ∈ series s → i = j := by
    intro i j _ _ _
    exact Subsingleton.elim i j
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨Q, hQ⟩ := E7RationalOriginalCoverR44.exists_original_cover_pair_from_series
    p hp hodd hF hE sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta
    hgate hLang horder a m hrange hm hnonabelian hsplit chi.val rho hrestrict
    (hf.2 chi).1 (hf.2 chi).2 (fun _ : Unit => series s) hsingle
    (fun _ t => t) (fun g _ psi hpsi => hseriesStable g psi hpsi) () chi.property
    Kchar hA hD hB residue hpublished hCE hcentralizer hfull coverN hS
    (lift chi).val.realization hchar
  refine ⟨Q, ?_⟩
  have hp3 : p ≠ 3 := by omega
  simpa only [torusOrder, if_neg hp3] using hQ

end Feit.E7OrderThreeOriginalMatchedR44
