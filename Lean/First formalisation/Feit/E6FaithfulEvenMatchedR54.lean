import Feit.E6FaithfulEvenUpperR54
import Feit.E6FaithfulNormCandidateR54
import Feit.CyclicNormMatchingTheorem
import Feit.E7ToralBrauerCarrierR54

/-! Faithful EF5/6 on the SAME upper and actual Lang carriers. The generic
Brauer scalar and cyclic norm theorem are applied at their literal scopes;
the E7 sign-centre/product geometry is not used. The final original caller
selects X once from the complete ordinary series and constructs its lower
family from raw fixed-locus and same-witness Lang data. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulEvenMatchedR54
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 (embedded)
open E7RationalSeriesBasicSetR44

/-- Intermediate original join: derive the scalar action and matched pair
for the SAME upper X, using its actual normal trace and the newly constructed
cubic-central line. Upper field bounds here are internal earlier outputs. -/
theorem from_same_upper
    {N G : Type} [Group N] [Fintype N] [Group G]
    [IsCyclic (Subgroup.center N)]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (hfaithful : Function.Injective rho.centralCharacter)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hnoncomm : ¬ IsMulCommutative N)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (a m kappa : ℕ) [NeZero kappa] (hkappa : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (horder : orderOf phi = 2 ^ a * m)
    (X : CharacterExtensions (normal phi) (embedded phi rho))
    (hA : BrauerRealisationInput (Ambient phi))
    (hX : X.val.field ≤ cyclotomicField (24 * 2 ^ a * kappa))
    (hvalues : ∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
      X (b : Ambient phi) ∈ cyclotomicField (24 * kappa))
    (F : G →* G) (i : N →* G) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (hfixed : ∀ x, F^[2 ^ a * m] x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0)
    (ha0 : orderOf a0 = 24 * kappa)
    (hd : Disjoint (Subgroup.center N) (Subgroup.zpowers a0))
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hLang : ∀ j : Fin (2 ^ a), ∃ b : G,
      b⁻¹ * F^[2 ^ a * m] b = (i (a0 ^ (kappa * (m * (j : ℕ)))))⁻¹ ∧
      ∀ z : Subgroup.center N, Commute b (i z)) :
    ∃ H : Subgroup (Ambient phi),
      ∃ P : CyclotomicMatchedPairData (normal phi) H
        (rho.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi)),
        P.alpha.field = cyclotomicField (24 * kappa) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hA.realise X.val.realization).representation ∧ P.lowerDimension = 1 := by
  classical
  let theta := rho.pullbackOfEquiv (normalEquiv phi).symm
  have hfamily (j : Fin (2 ^ a)) :
      ∃ D : CyclicNormMatching.Candidate (normal phi) (generatorElement phi) a 24 m kappa j,
        ∃ hZ : (Subgroup.center N).map (SemidirectProduct.inl : N →* Ambient phi) ≤ D.subgroup,
          ∀ z : Subgroup.center N,
            D.beta ⟨SemidirectProduct.inl z,hZ ⟨z,z.property,rfl⟩⟩ = rho.centralCharacter z := by
    obtain ⟨b,hb,hbZ⟩ := hLang j
    exact E6FaithfulNormCandidateR54.exists_original_candidate phi rho hfaithful hcard
      hnoncomm hinvariant F i hi hcompat a m kappa horder hfixed a0 hFa ha0 hd
      houter j b hb hbZ
  choose family hZ hbetaZ using hfamily
  have hcent : Subgroup.centralizer (normal phi : Set (Ambient phi)) =
      (Subgroup.center N).map (SemidirectProduct.inl : N →* Ambient phi) := by
    have hn : normal phi = (SemidirectProduct.inl : N →* Ambient phi).range :=
      SemidirectProduct.range_inl_eq_ker_rightHom.symm
    rw [hn]
    exact OuterSemidirectCentralizerR38.centralizer_normal (Subgroup.zpowers phi).subtype houter
  have htrace (j : Fin (2 ^ a)) (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) :
      theta.character ⟨d,(family j).proper.le ((family j).centralizer_le d.property)⟩ =
        theta.character 1 * ((family j).beta ⟨d,(family j).centralizer_le d.property⟩ : ℂ) := by
    obtain ⟨z,hz,he⟩ := hcent.le d.property
    have ht : (⟨d,(family j).proper.le ((family j).centralizer_le d.property)⟩ : normal phi) =
        normalEquiv phi z := Subtype.ext he.symm
    have hb : (⟨d,(family j).centralizer_le d.property⟩ : (family j).subgroup) =
        ⟨SemidirectProduct.inl z,hZ j ⟨z,hz,rfl⟩⟩ := Subtype.ext he.symm
    rw [ht,hb,hbetaZ j ⟨z,hz⟩]
    change rho.character z = rho.character 1 * (rho.centralCharacter ⟨z,hz⟩ : ℂ)
    rw [rho.character_one]
    exact rho.character_center ⟨z,hz⟩
  let R := (hA.realise X.val.realization).representation
  have hR (g : Ambient phi) : (R.character g : ℂ) = X g :=
    ((hA.realise X.val.realization).affords g).trans (congrFun X.val.realization_character g)
  obtain ⟨j,P,hfield,hdim,hupper,hlower,_,_⟩ :=
    CyclicNormMatching.exists_matched_pair (normal phi) theta X hA R hR
      (generatorElement phi) a 24 m kappa (B3FaithfulSemidirectR44.complement phi)
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder)
      (by decide) hkappa hcop hX hvalues family
      (fun j d v => E7ToralBrauerCarrierR54.extension_brauer_scalar (normal phi) theta X hA
        (family j).subgroup (family j).proper.le (family j).centralizer_le
        (family j).beta (htrace j) d v)
  exact ⟨_,P,hfield,hdim,hupper,hlower⟩

/-- Original EF5/6 composition: select the upper once, then construct its
actual Lang lower and common return. No upper, lower or matched outcome
is an input; original geometry and precise published source applications
remain internal. -/
theorem exists_original_pair
    {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hfield : rho.field = cyclotomicField 3)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (beta : MulAut N) (hbeta : Commute beta (phi ^ (2 ^ a)))
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {D : Type} [Group D] (series : D → Set (Irr (normal phi))) (s : D)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi)) (hd6 : d ∣ 6)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series s)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (s ^ k))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → D → D)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (r : ℕ) (hr : 0 < r) (h3r : 3 ∣ r)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s))
    {G : Type} [Group G] [IsCyclic (Subgroup.center N)]
    (hfaithful : Function.Injective rho.centralCharacter)
    (hcard : Nat.card (Subgroup.center N) = 3)
    (hnoncomm : ¬ IsMulCommutative N)
    (kappa : ℕ) [NeZero kappa] (hkappa : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (hrvalue : r = 3 * kappa)
    (F : G →* G) (i : N →* G) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (hfixed : ∀ x, F^[2 ^ a * m] x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0)
    (ha0 : orderOf a0 = 24 * kappa)
    (hd : Disjoint (Subgroup.center N) (Subgroup.zpowers a0))
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hLang : ∀ j : Fin (2 ^ a), ∃ b : G,
      b⁻¹ * F^[2 ^ a * m] b = (i (a0 ^ (kappa * (m * (j : ℕ)))))⁻¹ ∧
      ∀ z : Subgroup.center N, Commute b (i z)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      ∃ H : Subgroup (Ambient phi),
        ∃ P : CyclotomicMatchedPairData (normal phi) H
          (rho.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage (normal phi)),
          P.alpha.field = cyclotomicField (24 * kappa) ∧
          P.upperDimension = X.val.realization.degree ∧
          HEq P.upper (hA.realise X.val.realization).representation ∧ P.lowerDimension = 1 ∧
          X.val.field ≤ cyclotomicField (24 * 2 ^ a * kappa) ∧
          (CharacterExtensions.restriction (normal phi) (embedded phi rho)
            (B3OddMiddleDualityR44.middle phi (2 ^ a)) le_sup_left X).val.field = rho.field := by
  obtain ⟨X,_,hrestriction,hX,hvalues,_⟩ := E6FaithfulEvenUpperR54.exists_same_upper
    phi rho a m hm horder hfield hinvariant beta hbeta hdualN hA hNormal hMiddle
    series s d hparameterOrder hparameterDiv hd6 zeta hzeta hocc hSFT hpartition
    perm hperm Fbasis r hr h3r residue hpublished hCE
  have hu : 8 * 2 ^ a * r = 24 * 2 ^ a * kappa := by rw [hrvalue]; ring
  have hl : 8 * r = 24 * kappa := by rw [hrvalue]; ring
  rw [hu] at hX
  simp only [hl] at hvalues
  obtain ⟨H,P,hPF,hPd,hPX,hPl⟩ := from_same_upper phi rho hfaithful hcard hnoncomm
    hinvariant a m kappa hkappa hcop horder X hA hX hvalues F i hi hcompat
    hfixed a0 hFa ha0 hd houter hLang
  exact ⟨X,H,P,hPF,hPd,hPX,hPl,hX,hrestriction⟩

end Feit.E6FaithfulEvenMatchedR54
