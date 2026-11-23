import Feit.HigherBPairedOddFieldMatchingR54
import Feit.B3FaithfulSemidirectR44

/-! The original higher-B paired construction on the literal inner-field
ambient. Complement, order, centralizer, centre fixation and full stabilizer
are derived. Both matched pairs are constructed by the new original B14--15
applications. The actual prime-root/torus interpretation, structural outer
normal form, diagonal noninvariance and same-X upper field bounds remain
explicit internal data, not new published inputs or family inhabitants. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedFullActorR54
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HigherBPairedOriginalMatchingR54
open scoped MatrixGroups

variable {N : Type} [Group N] [Fintype N] (phi : MulAut N)

theorem actual_centralizer
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1) :
    Subgroup.centralizer ((normal phi) : Set (Ambient phi)) = (Subgroup.center (normal phi)).map (normal phi).subtype := by
  have h0 : Subgroup.centralizer ((normal phi) : Set (Ambient phi)) =
      (Subgroup.center N).map (SemidirectProduct.inl : N →* (Ambient phi)) := by
    change Subgroup.centralizer
      ((SemidirectProduct.rightHom : (Ambient phi) →* Subgroup.zpowers phi).ker : Set (Ambient phi)) = _
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
    exact OuterSemidirectCentralizerR38.centralizer_normal
      (Subgroup.zpowers phi).subtype houter
  rw [h0]
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨normalEquiv phi z,
      (Subgroup.centerCongr (normalEquiv phi) ⟨z, hz⟩).property, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    let z0 := (Subgroup.centerCongr (normalEquiv phi)).symm ⟨z, hz⟩
    refine ⟨z0.val, z0.property, ?_⟩
    have he : normalEquiv phi (z0 : N) = z :=
      congrArg Subtype.val
        ((Subgroup.centerCongr (normalEquiv phi)).apply_symm_apply ⟨z, hz⟩)
    exact congrArg (fun w : (normal phi) => (w : (Ambient phi))) he

theorem generator_commutes_of_fixed (x : (normal phi))
    (hx : phi ((normalEquiv phi).symm x) = (normalEquiv phi).symm x) :
    Commute (generatorElement phi) (x : (Ambient phi)) := by
  obtain ⟨n, rfl⟩ := (normalEquiv phi).surjective x
  apply SemidirectProduct.ext
  · simpa [generatorElement, generatorAut, SemidirectProduct.mul_left] using hx
  · simp [generatorElement]

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (iota : SL(3, F) × SL(2, F) →* (normal phi)) (basis : Module.Basis (Fin 2) F K)

theorem generator_commutes_center
    (hcenter : ∀ z : Subgroup.center (normal phi),
      (z : (normal phi)) = 1 ∨ (z : (normal phi)) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
    (hprime : ∀ x, phi ((normalEquiv phi).symm (iota x)) =
      (normalEquiv phi).symm (iota x)) (z : Subgroup.center (normal phi)) :
    Commute (generatorElement phi) ((z : (normal phi)) : (Ambient phi)) := by
  rcases hcenter z with hz | hz
  · change Commute (generatorElement phi) ((normal phi).subtype (z : (normal phi)))
    rw [hz, map_one]
    exact Commute.one_right _
  · change Commute (generatorElement phi) ((normal phi).subtype (z : (normal phi)))
    rw [hz]
    exact generator_commutes_of_fixed phi _ (hprime _)

variable (hiota : Function.Injective iota) (hneg : (-1 : F) ≠ 1)
  (hcenter : ∀ z : Subgroup.center (normal phi),
    (z : (normal phi)) = 1 ∨ (z : (normal phi)) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
  (hZ : Nat.card (Subgroup.center (normal phi)) = 2) (hnoncomm : ¬ IsMulCommutative (normal phi))
  (houter : ∀ q : Subgroup.zpowers phi,
    q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
  (hprime : ∀ x, phi ((normalEquiv phi).symm (iota x)) =
    (normalEquiv phi).symm (iota x))
  (delta : MulAut N) (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
  (rho : OrdinaryIrreducibleCharacter N)
  (hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x)
  (X : CharacterExtensions (normal phi) (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm)))
  (hBrauer : BrauerRealisationInput (Ambient phi))
  (d : Kˣ) (hd : orderOf d = 8) (p : ℕ) [CharP F p] (hp : p.Prime) (hodd : Odd p)

include basis hiota hneg hcenter hZ hnoncomm houter hprime hform hdiagonal hd hp hodd in
/-- Odd field-degree edge on the same original character and full stabilizer. -/
theorem original_odd_realization
    (m : ℕ) (horder : orderOf phi = m)
    (hX : X.val.field ≤ cyclotomicField (8 * p)) :
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (8 * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper (hBrauer.realise X.val.realization).representation ∧
      Q.pair.lowerDimension = 1 := by
  obtain ⟨P, hf, hr, hR, hl, _⟩ :=
    HigherBPairedOddFieldMatchingR54.exists_original_odd_field_pair (normal phi) iota basis
      hiota hneg hcenter hZ hnoncomm (rho.pullbackOfEquiv (normalEquiv phi).symm)
      X hBrauer (actual_centralizer phi houter) d hd p hp hodd
      (generatorElement phi) m (B3FaithfulSemidirectR44.complement phi)
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder)
      (fun t => generator_commutes_of_fixed phi _ (hprime _))
      (fun u => generator_commutes_of_fixed phi _ (hprime _))
      (generator_commutes_center phi iota hcenter hprime) hX
  let Q := B3PairedStabilizerR44.preserve_pair phi delta rho hform
    (B3FaithfulSemidirectR44.extension_field_invariant phi rho X) hdiagonal P
  exact ⟨Q, hf, hr, hR, hl⟩

variable {E : Type} [Field E] [Algebra K E] [Finite E]

include basis hiota hneg hcenter hZ hnoncomm houter hprime hform hdiagonal hd hp hodd in
/-- Even field-degree case with the derived finite-field norm, same X,
same root product, and full original character stabilizer. -/
theorem original_even_realization
    (hcard : Nat.card K = p ^ 2) (a m : ℕ) (horder : orderOf phi = 2 ^ a * m)
    (hperiod : SwappedFiniteFieldCarrier.period K E = 2 ^ a * m)
    (tau : Eˣ × Eˣ →* (Ambient phi))
    (hTd : ∀ t : Kˣ, tau (SwappedFiniteFieldCarrier.basePair K E p t) =
      ((iota (E7DiagonalPrimeLeviR44.normCorrected basis t, 1) : (normal phi)) : (Ambient phi)))
    (hF : ∀ t, generatorElement phi * tau t =
      tau (SwappedFiniteFieldNorm.action p t) * generatorElement phi)
    (hTN : ∀ t, tau t ∈ (normal phi))
    (hTU : ∀ t (u : Multiplicative F), Commute (tau t)
      ((iota (1, SL2BruhatCoordinatesR19.upperHom u) : (normal phi)) : (Ambient phi)))
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * p))
    (hvalues : ∀ b : ((normal phi) ⊔ Subgroup.zpowers (generatorElement phi ^ (2 ^ a)) : Subgroup (Ambient phi)),
      X (b : (Ambient phi)) ∈ cyclotomicField (8 * p)) :
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (8 * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper (hBrauer.realise X.val.realization).representation ∧
      Q.pair.lowerDimension = 1 := by
  obtain ⟨h, _, P, hf, hr, hR, hl, _⟩ :=
    exists_original_even_pair (normal phi) iota basis hiota hneg hcenter hZ hnoncomm
      (rho.pullbackOfEquiv (normalEquiv phi).symm) X hBrauer
      (actual_centralizer phi houter) d hd p hp hodd hcard
      (generatorElement phi) a m (B3FaithfulSemidirectR44.complement phi)
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder)
      hperiod tau hTd hF hTN hTU
      (fun u => generator_commutes_of_fixed phi _ (hprime _))
      (generator_commutes_center phi iota hcenter hprime) hX hvalues
  let Q := B3PairedStabilizerR44.preserve_pair phi delta rho hform
    (B3FaithfulSemidirectR44.extension_field_invariant phi rho X) hdiagonal P
  exact ⟨Q, hf, hr, hR, hl⟩

end Feit.HigherBPairedFullActorR54
