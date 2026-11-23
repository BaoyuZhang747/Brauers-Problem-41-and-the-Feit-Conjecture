import Feit.E6ZeroOrientedLineReturnsR57
import Feit.E6ZeroOrientedSameBLangR57
import Feit.E6ZeroAmbientCyclicLineR55

/-! Apply the original oriented return construction to the SAME finite
cyclic ambient, nonpure lift and transported line. Quotient period, ambient
line values, root power and coefficient bounds are derived from the literal
coordinates. The actual diagonal subgroup geometry remains an internal
application condition; no simple-group intersection or full actor is inferred. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedAmbientReturnsR57
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14 CyclicNormCarrier
open E7DiagonalPairOriginalUpperR44 (embedded)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

/-- The SAME nonpure lift has its actual cyclic quotient period. -/
theorem same_lift_period {N : Type} [Group N] [Finite N]
    (phi : MulAut N) (g : N) :
    period (normal phi) (⟨g,generatorAut phi⟩ : Ambient phi) = orderOf phi := by
  have hq : QuotientGroup.mk' (normal phi) (⟨g,generatorAut phi⟩ : Ambient phi) =
      CyclicAutomorphismAmbient.generator phi :=
    (quotientEquiv phi).injective rfl
  change orderOf (QuotientGroup.mk' (normal phi) _) = _
  rw [hq,generator_order]

/-- Transport the prescribed line once and use the actual nontrivial power
to construct the same lower line for every coefficient return. -/
theorem from_same_lang_data
    {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hfield : rho.field = cyclotomicField 3)
    (a m kappa : ℕ) [NeZero kappa] (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (horder : orderOf phi = 2 ^ a * m)
    (hA : BrauerRealisationInput (Ambient phi))
    (X : CharacterExtensions (normal phi) (embedded phi rho))
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * (3 * kappa)))
    {r : ℕ} (R : Representation cyclotomicClosure (Ambient phi) (Fin r → cyclotomicClosure))
    (hR : ∀ z : Ambient phi, (R.character z : ℂ) = X z)
    (j : Fin (2 ^ a))
    (hphase : CyclicNormExtensionReturns.returnLine (normal phi) (embedded phi rho) X
      (cyclotomicField (24 * kappa))
      ((CyclicNormGeneratorLift.base_le a).trans (CyclicNormGeneratorLift.ambient_le a))
      (cubic_base_bound phi rho hfield kappa) hA
      (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop)
      (QuotientGroup.mk' (normal phi) (generatorElement phi)) =
      CyclotomicKummerCocycle.complexRatio (E6ZeroNeutralPhaseCallersR55.standardPhase a j)
        (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop).val)
    (x g : N)
    (hpower : (⟨g,generatorAut phi⟩ : Ambient phi) ^ (2 ^ a * m) =
      SemidirectProduct.inl ((x ^ kappa) ^ (m * j.val)))
    (hcomm : Commute (⟨g,generatorAut phi⟩ : Ambient phi) (SemidirectProduct.inl x))
    (lambda : Subgroup.zpowers x →* ℂˣ)
    (hlambda : characterField (fun z => (lambda z : ℂ)) = cyclotomicField (24 * kappa))
    (htpower : (Units.map cyclotomicClosure.subtype.toMonoidHom
      (E6ZeroNeutralPhaseCallersR55.standardPhase a j)) ^ (2 ^ a * m) =
      lambda ((⟨x,Subgroup.mem_zpowers x⟩ ^ kappa) ^ (m * j.val)))
    (Delta : Subgroup (Ambient phi)) (hDelta : Delta ≤ normal phi)
    (hc : ∀ l : E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x,
      ∀ d : Delta, Commute (l : Ambient phi) (d : Ambient phi))
    (hdisjoint : E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x ⊓ Delta = ⊥)
    (hnormalizes : (⟨g,generatorAut phi⟩ : Ambient phi) ∈ Subgroup.normalizer (Delta : Set (Ambient phi))) :
    let L := E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x
    let h : Ambient phi := ⟨g,generatorAut phi⟩
    carrier (L ⊔ Delta) h ⊓ normal phi = L ⊔ Delta ∧
      ∃ beta : (L ⊔ Delta : Subgroup (Ambient phi)) →* ℂˣ,
        (∀ l : L, beta (Subgroup.inclusion le_sup_left l) =
          E6ZeroAmbientCyclicLineR55.line (Subgroup.zpowers phi).subtype x lambda l) ∧
        (∀ d : Delta, beta (Subgroup.inclusion le_sup_right d) = 1) ∧
        characterField (fun z => (beta z : ℂ)) = cyclotomicField (24 * kappa) ∧
        ∃ Y : carrier (L ⊔ Delta) h →* ℂˣ,
          (∀ c : (L ⊔ Delta : Subgroup (Ambient phi)),
            Y (Subgroup.inclusion (le_carrier (L ⊔ Delta) h) c) = beta c) ∧
          Y (CyclicNormCarrier.generator (L ⊔ Delta) h) =
            Units.map cyclotomicClosure.subtype.toMonoidHom (E6ZeroNeutralPhaseCallersR55.standardPhase a j) ∧
          ∀ sigma : (IntermediateField.restrict
            ((CyclicNormGeneratorLift.base_le a (B := 24) (p := kappa)).trans
              (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
            Nonempty (CyclotomicCommonReturn (normal phi) (carrier (L ⊔ Delta) h)
              R (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  let L := E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x
  let h : Ambient phi := ⟨g,generatorAut phi⟩
  let lam := E6ZeroAmbientCyclicLineR55.line (Subgroup.zpowers phi).subtype x lambda
  let c : L := (E6ZeroAmbientCyclicLineR55.generator (Subgroup.zpowers phi).subtype x ^ kappa) ^ (m * j.val)
  have hLD : L ≤ normal phi := by
    intro z hz
    change z ∈ (Subgroup.zpowers x).map (SemidirectProduct.inl : N →* Ambient phi) at hz
    obtain ⟨n,hn,rfl⟩ := hz
    exact (normalEquiv phi n).property
  have hh : QuotientGroup.mk' (normal phi) h =
      QuotientGroup.mk' (normal phi) (generatorElement phi) :=
    (quotientEquiv phi).injective rfl
  have hhL : h ∈ Subgroup.centralizer (L : Set (Ambient phi)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    change z ∈ E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x at hz
    rw [E6ZeroAmbientCyclicLineR55.lower_eq_zpowers] at hz
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact (hcomm.zpow_right k).eq.symm
  have hcval : (c : Ambient phi) = SemidirectProduct.inl ((x ^ kappa) ^ (m * j.val)) := by
    simp only [c,Subgroup.coe_pow,E6ZeroAmbientCyclicLineR55.generator_value,map_pow]
  have hcpower : h ^ (2 ^ a * m) = (c : Ambient phi) := hpower.trans hcval.symm
  have htp : (Units.map cyclotomicClosure.subtype.toMonoidHom
      (E6ZeroNeutralPhaseCallersR55.standardPhase a j)) ^ (2 ^ a * m) = lam c := by
    exact htpower.trans (E6ZeroAmbientCyclicLineR55.line_power_value
      (Subgroup.zpowers phi).subtype x lambda kappa (m * j.val)).symm
  have hlam : characterField (fun z => (lam z : ℂ)) = cyclotomicField (24 * kappa) :=
    (E6ZeroAmbientCyclicLineR55.line_field (Subgroup.zpowers phi).subtype x lambda).trans hlambda
  have hXE : X.val.field ≤ cyclotomicField (24 * 2 ^ a * kappa) := by
    have he : 8 * 2 ^ a * (3 * kappa) = 24 * 2 ^ a * kappa := by ring
    simpa only [he] using hX
  have htE : (E6ZeroNeutralPhaseCallersR55.standardPhase a j : ℂ) ∈
      cyclotomicField (24 * 2 ^ a * kappa) :=
    E6ZeroNeutralPhaseCallersR55.standardPhase_mem a j _
      (cyclotomicField_le_of_dvd (dvd_mul_right (24 * 2 ^ a) kappa))
  obtain ⟨hi,beta,hbL,hbD,hbf,Y,hYB,hYh,hreturns⟩ :=
    E6ZeroOrientedLineReturnsR57.exists_same_line_and_returns
      (normal phi) (embedded phi rho) X (cyclotomicField (24 * kappa))
      (cyclotomicField (24 * 2 ^ a * kappa)) (CyclicNormGeneratorLift.base_le a)
      (CyclicNormGeneratorLift.ambient_le a) (cubic_base_bound phi rho hfield kappa)
      hA R hR L Delta hLD hDelta hc hdisjoint (generatorElement phi) h hh hhL hnormalizes
      (2 ^ a * m) ((same_lift_period phi g).trans horder) c hcpower lam
      (E6ZeroNeutralPhaseCallersR55.standardPhase a j) htp (le_of_eq hlam) hXE htE
      (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop)
      (CyclicNormGeneratorLift.generator_generates a (by decide : 4 ∣ 24) hk hcop) hphase
  exact ⟨hi,beta,hbL,hbD,hbf.trans hlam,Y,hYB,hYh,hreturns⟩

end Feit.E6ZeroOrientedAmbientReturnsR57
