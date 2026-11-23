import Feit.EvenDOriginalQuotientSourceR48

/-! The original full field/graph skew-Levi actor, for arbitrary proper
Levi type. Reuse the existing raw quotient source and constructed geometric
matched theorem; no toral/A1 order bound is imposed. In particular Case1
A1^3 uses its exact 2-part 3f against 12f for D4. The same selected lower
character reaches the original common Levi and full stabilizer. Ordinary
series/normal DL comparison and original algebraic geometry remain precise
cited inputs; no constructed virtual or matched output is a premise. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalFullGeometricMatchedR48
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct
open CyclicQuotientActionExtension E6O8OriginalKernelCoordinatesR44
open EvenDOriginalLeviKernelR45 EvenDOriginalLeviKernelIdentitiesR45
open EvenDOriginalLeviKernelFieldR45 EvenDOriginalFieldQuotientR46

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (D : EvenDOriginalQuotientSourceR48.Source chi H M R E s)
local instance : Finite (S ⋊[D.a] D.B) :=
  Finite.of_equiv (S × D.B) SemidirectProduct.equivProd.symm

local notation "N" => EvenDOriginalAmbientFibreR44.normal D.a
local notation "L" => EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab
local notation "K0" => kernel D.a D.Gamma L
local notation "Kact" => EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint
local notation "lift" => fieldLift D.a D.M D.b D.hab D.sigma
local notation "sU" => EvenDOriginalLeviKernelR45.radicalAction D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint D.i D.leviRadical D.graphRadical D.hLevi D.hGraph
local notation "hsU" => original_radical_square D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint D.i D.leviRadical D.graphRadical D.hLevi D.hGraph
local notation "ho" => Eq.trans (original_field_order D.a D.M D.b D.hab D.Gamma D.sigma) D.hfieldOrder
local notation "hg" => original_field_generator D.a D.M D.b D.hab D.Gamma D.sigma D.hspan
local notation "hpsi" => original_field_covariance D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint D.sigma D.psi D.hfield D.hgraphField
local notation "eta" => normalPoints D.a D.k D.G D.e
local notation "hperiod" => EvenDOriginalQuotientMatchedR46.original_field_period D.a D.sigma D.r D.k D.e D.he D.psi D.F D.hfield D.hfixed D.hroot D.houter
local notation "hpower" => original_scheme_power D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint D.sigma (D.r+1) hperiod ho D.psi D.F D.hroot
local notation "hK" => original_normal_covariance D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint
local notation "ha" => EvenDOriginalQuotientMatchedR46.original_normal_field D.a D.M D.b D.hab D.sigma D.k D.e D.psi D.hfield
local notation "hNH" => normal_intersection_le_kernel D.a D.M D.b D.hab D.Gamma
local notation "hiInner" => original_intersection_inner D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint
local notation "hCH" => centralizer_le_kernel D.a D.M D.b D.hab D.Gamma D.hcentre D.houter
local notation "hzero" => original_whole_centralizer_identity D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint D.hcentre D.houter
local notation "hF" => (fun n : N => D.hfixed (MulEquiv.symm (EvenDOriginalAmbientFibreR44.normalEquiv D.a) n))

/-- The full original actor is constructed from the raw quotient source. -/
theorem original_full_geometric_matched
    (hproper : D.M≠⊤)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val=MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    ∃ beta : Irr M, beta ∈ E ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        P.pair.alpha.field=beta.field := by
  have hresult : ∃ theta : Irr (Subgroup.subgroupOf N L), theta ∈ D.series ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization
        ((conjugationImage N).map
          (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv D.a).symm).toMonoidHom),
        P.pair.alpha.field=theta.field := by
    have hC : VirtualDiagonalCentralizer.centralizer N ≤ L := by
      rw [EvenDOriginalVirtualMatchedR44.centralizer_eq_bot D.a D.hcentre D.houter]
      exact bot_le
    obtain ⟨theta,ht,htrace,P0,hD⟩ :=
      E6ProperLeviConstructedFiberMatchedR43.exists_original_realization
        D.k D.i N L K0 lift Kact sU hsU D.r ho hg D.psi hpsi D.j D.hi D.hft D.hqc D.haff D.hred
        D.hQuotient D.hOrbit D.Q D.T D.step D.hstep D.hImage eta D.F hF hpower hK ha hNH hiInner hCH hzero
        D.p D.hp D.C D.hInt D.ell (EvenDOriginalAmbientFibreR44.supplement D.a D.M D.b D.hab)
        (EvenDOriginalAmbientFibreR44.proper D.a D.M D.b D.hab hproper) hC
        (EvenDOriginalVirtualMatchedR44.upper D.a chi)
        (EvenDOriginalVirtualMatchedR44.upper_invariant D.a chi D.hchi)
        D.R D.series D.s D.d D.hSigned D.hseries D.hCovariance D.hGalois D.hComparison hBrauer
    refine ⟨theta,ht,P0.originalCoordinates
      (EvenDOriginalAmbientFibreR44.normalEquiv D.a).symm chi.realization _ ?_ rfl,?_⟩
    · intro n
      simp only [Irr.realization_character,EvenDOriginalVirtualMatchedR44.upper,VirtualFiberProduct.pullbackIrr_apply]
    · simpa only [CyclotomicMatchedPairRealization.originalCoordinates_alpha] using hD
  have haction : (conjugationImage (EvenDOriginalAmbientFibreR44.normal D.a)).map
      (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv D.a).symm).toMonoidHom=
      fullAmbient chi := by
    change (conjugationAction (EvenDOriginalAmbientFibreR44.normal D.a)).range.map _ = _
    rw [← MonoidHom.range_comp]
    change (EvenDOriginalBranchEmbeddingR46.action D.a).range=fullAmbient chi
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      apply (Irr.automorphism_eq_self_iff _ chi).mpr
      intro n
      rw [action_apply,Irr.apply_conj,D.hchi]
    · intro hu
      obtain ⟨n,z,hu⟩ := hfull ⟨u,hu⟩
      refine ⟨⟨n,z⟩,?_⟩
      rw [action_eq]
      exact hu.symm
  rw [haction] at hresult
  obtain ⟨theta,ht,P,hP⟩ := hresult
  let beta0 := pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv
    D.a D.M D.b D.hab) theta
  have hseries : beta0 ∈ EvenDOriginalBranchFromNormalR47.originalSeries
      D.a D.M D.b D.hab D.series := ⟨theta,ht,rfl⟩
  let beta := pullbackIrr
    (EvenDOriginalConjugatedSeriesR46.lowerConjugation D.M M D.c D.hConj).symm beta0
  have hb : beta ∈ E := D.hSeriesTransport beta0 hseries
  have hfield : beta.field=theta.field := by
    simp only [beta,beta0,VirtualCentralizer.pullbackIrr_field]
  exact ⟨beta,hb,P,hP.trans hfield.symm⟩


/-- Case1's actual A1^3 order formulas force strict properness in both
rational forms, before the same original full-actor conclusion is built. -/
theorem original_A1_cubed_full_stabilizer
    (f : ℕ) (hf : 0<f)
    (hS2 : (Nat.card S).factorization 2=12*f)
    (hM2 : (Nat.card D.M).factorization 2≤3*f)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val=MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    ∃ beta : Irr M, beta ∈ E ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        P.pair.alpha.field=beta.field := by
  have hproper : D.M≠⊤ := by
    intro heq
    have hcard : Nat.card D.M=Nat.card S := by rw [heq,Subgroup.card_top]
    have hbound : 12*f≤3*f := by simpa only [hcard,hS2] using hM2
    omega
  exact original_full_geometric_matched chi H M R E s D hproper hfull hBrauer

end Feit.EvenDOriginalFullGeometricMatchedR48
