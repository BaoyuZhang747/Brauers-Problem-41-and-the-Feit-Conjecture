import Feit.E6ZeroOrientedOddUpperR57
import Feit.E6ZeroOrientedSameLineMatchedR57
import Feit.E6ZeroSameDiagonalCoverR55

/-! The original odd-period oriented pair, including the actual twisted
cyclic actor when its period is odd. ONE odd-duality upper and ONE prescribed
line on the original unconjugated cyclic subgroup give the lower Y and full
cover pair. The pure lift has actual order f; the phase is the literal
standardPhase 0 0 = 1. No even-period Lang or F-squared model is substituted.
Actual original generator, torus/kernel, simple trace and cover data remain
the structural application inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedOddMatchedR57
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 (embedded)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

theorem from_original_odd_period
    {N T C Q : Type} [Group N] [Fintype N] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (phi beta : MulAut N) (hcomm : Commute beta phi)
    (rho : OrdinaryIrreducibleCharacter N) (hfield : rho.field = cyclotomicField 3)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (f : ℕ) (hodd : Odd f) (horder : orderOf phi = f)
    (hA : BrauerRealisationInput (Ambient phi))
    (kappa : ℕ) [NeZero kappa] (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (x : N) (hxorder : orderOf x = 24 * kappa) (hfixed : phi x = x)
    (Delta : Subgroup N) [IsMulCommutative Delta]
    (hcentral : ∀ d ∈ Delta, Commute x d)
    (hdisjoint : Subgroup.zpowers x ⊓ Delta = ⊥)
    (hstable : ∀ d ∈ Delta, phi d ∈ Delta)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S).Normal]
    (hxS : x ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient phi →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hdualS : ∀ s, chi (gamma s) = star (chi s))
    (hform : ∀ t : MulAut S, ∃ b : Ambient phi, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient phi →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * kappa) ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨X,hXN,hXfield,_hXdual,hpure⟩ :=
    E6ZeroOrientedOddUpperR57.exists_original_cubic_upper
      phi beta hcomm rho hfield hinv hdualN f hodd horder hA
  obtain ⟨lambda,hvalue,hlambda⟩ := E6CyclicSubgroupR38.prescribed_line
    x (24 * kappa) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne kappa))) hxorder
  have hmiddle : ∀ b : B3OddMiddleDualityR44.middle phi (2 ^ 0),
      X (b : Ambient phi) ∈ rho.field := by
    intro b
    have hb := mem_characterField (X.val : Ambient phi → ℂ) (b : Ambient phi)
    change X (b : Ambient phi) ∈ X.val.field at hb
    simpa only [hXfield,hfield] using hb
  obtain ⟨j,hphase⟩ := E6ZeroOrientedCanonicalPhaseR57.phase_for_same_upper
    phi rho hfield 0 kappa hk hcop hA X hmiddle
  have hj : j = 0 := by
    have h : j.val < 1 := by simpa only [pow_zero] using j.isLt
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  subst j
  have hphaseOne : E6ZeroNeutralPhaseCallersR55.standardPhase 0 0 = 1 := by
    simp [E6ZeroNeutralPhaseCallersR55.standardPhase]
  let L := E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x
  let DeltaA : Subgroup (Ambient phi) := Delta.map SemidirectProduct.inl
  have hc : ∀ l : L, ∀ d : DeltaA, Commute (l : Ambient phi) (d : Ambient phi) := by
    intro l d
    obtain ⟨l0,hl,hel⟩ := Subgroup.mem_map.mp l.property
    obtain ⟨d0,hd,hed⟩ := Subgroup.mem_map.mp d.property
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp hl
    rw [← hel,← hed,← hz]
    exact ((hcentral d0 hd).zpow_left z).map SemidirectProduct.inl
  have hd : L ⊓ DeltaA = ⊥ := by
    change (Subgroup.zpowers x).map (SemidirectProduct.inl : N →* Ambient phi) ⊓
      Delta.map SemidirectProduct.inl = ⊥
    rw [← Subgroup.map_inf _ _ _ SemidirectProduct.inl_injective,hdisjoint,Subgroup.map_bot]
  have hDelta : DeltaA ≤ normal phi := by
    intro z hz
    obtain ⟨d,hd0,rfl⟩ := Subgroup.mem_map.mp hz
    exact (normalEquiv phi d).property
  have hn : (⟨1,generatorAut phi⟩ : Ambient phi) ∈
      Subgroup.normalizer (DeltaA : Set (Ambient phi)) := by
    apply Subgroup.mem_normalizer_fintype
    intro y hy
    obtain ⟨d,hd0,rfl⟩ := Subgroup.mem_map.mp hy
    have he : (generatorElement phi) * SemidirectProduct.inl d *
        (generatorElement phi)⁻¹ = SemidirectProduct.inl (phi d) := by
      have hact : ((Subgroup.zpowers phi).subtype (generatorAut phi)) d = phi d := rfl
      have hconj : generatorElement phi * SemidirectProduct.inl d *
          (generatorElement phi)⁻¹ =
          SemidirectProduct.inl (((Subgroup.zpowers phi).subtype (generatorAut phi)) d) := by
        simpa only [generatorElement,map_inv] using
          (SemidirectProduct.inl_aut (generatorAut phi) d).symm
      exact hconj.trans (congrArg (SemidirectProduct.inl : N →* Ambient phi) hact)
    change generatorElement phi * SemidirectProduct.inl d * (generatorElement phi)⁻¹ ∈ DeltaA
    rw [he]
    exact Subgroup.mem_map.mpr ⟨phi d,hstable d hd0,rfl⟩
  have hp : (⟨1,generatorAut phi⟩ : Ambient phi) ^ (2 ^ 0 * f) =
      SemidirectProduct.inl ((x ^ kappa) ^ (f * (0 : Fin (2 ^ 0)).val)) := by
    have hg : generatorElement phi = (⟨1,generatorAut phi⟩ : Ambient phi) := rfl
    rw [hg] at hpure
    simpa only [pow_zero,one_mul,Fin.val_zero,mul_zero,map_one] using hpure
  have hcx : Commute (⟨1,generatorAut phi⟩ : Ambient phi) (SemidirectProduct.inl x) := by
    apply SemidirectProduct.ext
    · simpa [generatorAut,SemidirectProduct.mul_left] using hfixed
    · simp [SemidirectProduct.mul_right]
  have htp : (Units.map cyclotomicClosure.subtype.toMonoidHom
      (E6ZeroNeutralPhaseCallersR55.standardPhase 0 0)) ^ (2 ^ 0 * f) =
      lambda ((⟨x,Subgroup.mem_zpowers x⟩ ^ kappa) ^ (f * (0 : Fin (2 ^ 0)).val)) := by
    simp only [hphaseOne,map_one,one_pow,Fin.val_zero,mul_zero,pow_zero]
  have hX : X.val.field ≤ cyclotomicField (8 * 2 ^ 0 * (3 * kappa)) := by
    have he : 8 * 2 ^ 0 * (3 * kappa) = 24 * kappa := by ring
    rw [hXfield,he]
    exact cyclotomicField_le_of_dvd (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) kappa)
  let RB := hA.realise X.val.realization
  have hR : ∀ z : Ambient phi, (RB.representation.character z : ℂ) = X z := by
    intro z
    exact (RB.affords z).trans (congrFun X.val.realization_character z)
  obtain ⟨hHD,betaL,hbetaL,_hbetaD,hbetaField,Y,hYB,hYh,_hreturns⟩ :=
    E6ZeroOrientedAmbientReturnsR57.from_same_lang_data
      phi rho hfield 0 f kappa hk hcop (by simpa only [pow_zero,one_mul] using horder)
      hA X hX RB.representation hR 0 hphase x 1 hp hcx lambda hlambda htp DeltaA hDelta hc hd hn
  have hLS : L ≤ E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S :=
    Subgroup.map_mono (Subgroup.zpowers_le.mpr hxS)
  have hSDDelta : E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S ⊔
      DeltaA = normal phi := by
    change S.map (SemidirectProduct.inl : N →* Ambient phi) ⊔ Delta.map SemidirectProduct.inl = normal phi
    rw [hSkernel,hDeltaModel]
    have hcover := E6ZeroSameDiagonalCoverR55.same_ambient_diagonal_covers
      boundary torus connecting hnaturality honto hcard P (SemidirectProduct.inl : N →* Ambient phi)
    simpa only [SemidirectProduct.range_inl_eq_ker_rightHom,normal] using hcover
  have hLambda := (E6ZeroAmbientCyclicLineR55.line_field
    (Subgroup.zpowers phi).subtype x lambda).trans hlambda
  have hXE : X.val.field ≤ cyclotomicField (24 * 2 ^ 0 * kappa) := by
    have he : 8 * 2 ^ 0 * (3 * kappa) = 24 * 2 ^ 0 * kappa := by ring
    simpa only [he] using hX
  have htE : (E6ZeroNeutralPhaseCallersR55.standardPhase 0 0 : ℂ) ∈
      cyclotomicField (24 * 2 ^ 0 * kappa) := by
    rw [hphaseOne]
    exact one_mem _
  exact E6ZeroOrientedSameLineMatchedR57.from_same_line phi S rho chi hrestrict hchiField X
    L DeltaA hLS hDelta hc hSDDelta hnoncomm 1 hHD
    (E6ZeroAmbientCyclicLineR55.line (Subgroup.zpowers phi).subtype x lambda)
    betaL Y hYB hbetaL (cyclotomicField (24 * kappa)) (cyclotomicField (24 * 2 ^ 0 * kappa))
    (CyclicNormGeneratorLift.base_le 0) (CyclicNormGeneratorLift.ambient_le 0)
    (cubic_base_bound phi rho hfield kappa) hLambda hbetaField hXE
    (E6ZeroNeutralPhaseCallersR55.standardPhase 0 0) htE hYh hA (hSub _)
    (CyclicNormGeneratorLift.generator 0 (by decide : 4 ∣ 24) hk hcop)
    (CyclicNormGeneratorLift.generator_generates 0 (by decide : 4 ∣ 24) hk hcop) hphase
    jAut hjAut hconj gamma hdualS hform piQ hpiQ hkerQ chiQ hinflate lift hlift hBB hBU

end Feit.E6ZeroOrientedOddMatchedR57
