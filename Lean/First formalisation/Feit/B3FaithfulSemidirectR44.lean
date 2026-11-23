import Feit.B3FaithfulOriginalMatchingR43
import Feit.B3PairedStabilizerR44
import Feit.OuterSemidirectCentralizerR38
import Feit.CyclicAutomorphismRepresentationR14

/-! The faithful B3 construction on the literal N semidirect <phi>.
The normal complement, full centralizer, ambient torus covariance and final
full character-stabilizer action are derived. The independent original
Spin-factor and connected-torus dictionaries are explicit. Upper bounds are
exactly those supplied by cla:b-paired-field; no matching conclusion is an input.
All R43 lower and fixed-upper representations are reused without change. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3FaithfulSemidirectR44
open scoped MatrixGroups
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3FaithfulProductLineR43 E6CyclicSubgroupR38
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable {N : Type*} [Group N] [Fintype N] (phi : MulAut N)

theorem complement : (normal phi).IsComplement' (Subgroup.zpowers (generatorElement phi)) := by
  classical
  have hrange : (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi).range =
      Subgroup.zpowers (generatorElement phi) := by
    have htop : Subgroup.zpowers (generatorAut phi) = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
    rw [generatorElement, ← MonoidHom.map_zpowers, htop, ← MonoidHom.range_eq_map]
  rw [← hrange]
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_iff_inf_le.mpr
    rintro x ⟨hx, q, rfl⟩
    have hq : q = 1 := hx
    simpa only [hq, map_one] using (Subgroup.one_mem (⊥ : Subgroup (Ambient phi)))
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    exact ⟨SemidirectProduct.inl x.left, (by simp [normal]),
      SemidirectProduct.inr x.right, ⟨x.right, rfl⟩,
      (SemidirectProduct.mk_eq_inl_mul_inr x.right x.left).symm⟩

theorem generator_order : orderOf (generatorElement phi) = orderOf phi :=
  (orderOf_injective (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi)
    SemidirectProduct.inr_injective (generatorAut phi)).trans
      (orderOf_injective (Subgroup.zpowers phi).subtype Subtype.val_injective
        (generatorAut phi)).symm

theorem centralizer_from_outer (z : N)
    (hZ : Subgroup.center N = Subgroup.zpowers z)
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1) :
    Subgroup.centralizer ((normal phi : Subgroup (Ambient phi)) : Set (Ambient phi)) =
      Subgroup.zpowers (SemidirectProduct.inl z) := by
  have h := OuterSemidirectCentralizerR38.centralizer_normal
    (Subgroup.zpowers phi).subtype houter
  rw [hZ, MonoidHom.map_zpowers] at h
  simpa only [SemidirectProduct.range_inl_eq_ker_rightHom, normal] using h

theorem extension_restrict (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions (normal phi)
      (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm))) (n : N) :
    X (SemidirectProduct.inl n) = rho.character n := by
  exact X.property (normalEquiv phi n)

theorem extension_field_invariant (rho : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions (normal phi)
      (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm))) (n : N) :
    rho.character (phi n) = rho.character n := by
  rw [← extension_restrict phi rho X, ← extension_restrict phi rho X]
  change X.val (SemidirectProduct.inl (((Subgroup.zpowers phi).subtype (generatorAut phi)) n)) = _
  rw [SemidirectProduct.inl_aut]
  simpa only [map_inv] using Irr.apply_conj X.val (SemidirectProduct.inl n)
    (SemidirectProduct.inr (generatorAut phi))

variable {F K : Type*} [Field F] [Field K] [Finite K]

/-- Full faithful-pair conclusion on the original finite group, conditional
only on the displayed structural/source dictionaries and paired-field upper
input. No subgroup, lower line, finite norm, scalar agreement or relation is
supplied. The exact Q(zeta_8p) lower field is retained in the realization. -/
theorem original_realization
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hK : Nat.card K = p ^ 2)
    (j : SL(2, K) × SL(2, F) →* N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hnoncomm : ¬ IsMulCommutative N)
    (hZ : Subgroup.center N = Subgroup.zpowers (j (diagonalHom (-1), 1)))
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (a m : ℕ) (horder : orderOf phi = 2 ^ a * m)
    {T : Type*} [CommGroup T] (psi : MulAut T)
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (2 ^ a * m)) b = t)
    (iota : fixedTorus psi (2 ^ a * m) →* N)
    (td : Kˣ → fixedTorus psi (2 ^ a * m))
    (hTd : ∀ t, iota (td t) = j (diagonalHom t, 1))
    (hTdFixed : ∀ t, torusAutomorphism psi (2 ^ a * m) (td t) = td t)
    (hF : ∀ t, phi (iota t) = iota (torusAutomorphism psi (2 ^ a * m) t))
    (hTU : ∀ t (u : Multiplicative F),
      Commute (iota t) (j (1, SL2BruhatCoordinatesR19.upperHom u)))
    (hU : ∀ u : Multiplicative F,
      phi (j (1, SL2BruhatCoordinatesR19.upperHom u)) =
        j (1, SL2BruhatCoordinatesR19.upperHom u))
    (delta : MulAut N) (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (rho : OrdinaryIrreducibleCharacter N)
    (hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x)
    (X : CharacterExtensions (normal phi)
      (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm)))
    (hBrauer : BrauerRealisationInput (Ambient phi))
    (hfaithful : rho.character (j (diagonalHom (-1), 1)) = -rho.character 1)
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * p))
    (hvalues : ∀ b : (normal phi ⊔ Subgroup.zpowers (generatorElement phi ^ (2 ^ a)) :
      Subgroup (Ambient phi)), X (b : Ambient phi) ∈ cyclotomicField (8 * p)) :
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (8 * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      Q.pair.lowerDimension = 1 := by
  classical
  let inl : N →* Ambient phi := SemidirectProduct.inl
  let jA := inl.comp j
  let iotaA := inl.comp iota
  have hkerA : ∀ x, jA x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1 := by
    intro x
    change inl (j x) = 1 ↔ _
    rw [show inl (j x) = 1 ↔ j x = 1 from
      ⟨fun h => SemidirectProduct.inl_injective (h.trans (map_one inl).symm),
        fun h => h ▸ map_one inl⟩]
    exact hker x
  have hNC : ¬ IsMulCommutative (normal phi) := by
    intro hc
    letI := hc
    apply hnoncomm
    refine ⟨⟨fun x y => (normalEquiv phi).injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm' (normalEquiv phi x) (normalEquiv phi y)]
  have hFA : ∀ t, generatorElement phi * iotaA t =
      iotaA (torusAutomorphism psi (2 ^ a * m) t) * generatorElement phi := by
    intro t
    apply SemidirectProduct.ext
    · simpa [generatorElement, generatorAut, iotaA, inl, SemidirectProduct.mul_left] using hF t
    · simp [generatorElement, iotaA, inl]
  have hUA (u : Multiplicative F) :
      Commute (generatorElement phi) (jA (1, SL2BruhatCoordinatesR19.upperHom u)) := by
    apply SemidirectProduct.ext
    · simpa [generatorElement, generatorAut, jA, inl, SemidirectProduct.mul_left] using hU u
    · simp [generatorElement, jA, inl]
  have hfaithfulA : X (jA (diagonalHom (-1), 1)) = -X 1 := by
    change X (SemidirectProduct.inl (j (diagonalHom (-1), 1))) = -X 1
    rw [extension_restrict phi rho X, hfaithful]
    congr 1
    simpa only [map_one] using (extension_restrict phi rho X 1).symm
  obtain ⟨d, hd, h, hquot, P, hf, hr, hR, hl, hi⟩ :=
    B3FaithfulOriginalMatchingR43.exists_original_faithful_pair (normal phi) jA
      p hp hodd hK (fun _ => by simp [jA, inl, normal]) hkerA hNC
      (centralizer_from_outer phi (j (diagonalHom (-1), 1)) hZ houter)
      (generatorElement phi) a m (complement phi) ((generator_order phi).trans horder)
      psi hLang iotaA td (fun t => congrArg inl (hTd t)) hTdFixed hFA
      (fun _ => by simp [iotaA, inl, normal]) (fun t u => (hTU t u).map inl) hUA
      (rho.pullbackOfEquiv (normalEquiv phi).symm) X hBrauer hfaithfulA hX hvalues
  let Q := B3PairedStabilizerR44.preserve_pair phi delta rho hform
    (extension_field_invariant phi rho X) hdiagonal P
  exact ⟨Q, hf, hr, hl⟩

end Feit.B3FaithfulSemidirectR44
