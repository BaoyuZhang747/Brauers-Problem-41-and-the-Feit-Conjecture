import Feit.EvenDOriginalQuotientSourceR48

/-! Case3 when the geometric actor is already the full outer stabilizer.
The actual raw quotient geometry produces the matched pair; its same
selected lower character is returned to the original common Levi. The
finite inner-times-outer normal form identifies the full action image.
This covers the A=A3 route without using the separate 3 minus 2 argument. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalSingleGeometricMatchedR48
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (G : EvenDOriginalQuotientSourceR48.Source chi H M R E s)

local instance : Finite (S ⋊[G.a] G.B) :=
  Finite.of_equiv (S × G.B) SemidirectProduct.equivProd.symm

/-- The single actual geometric construction gives the original full
stabilizer conclusion with the field of its selected common-Levi character. -/
theorem original_single_geometric_full_stabilizer
    (f : ℕ) (hf : 0<f)
    (hS2 : (Nat.card S).factorization 2=12*f)
    (hM2 : (Nat.card G.M).factorization 2≤f)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : G.B,
      u.val=MulAut.conj n * G.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    ∃ beta : Irr M, beta ∈ E ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        P.pair.alpha.field=beta.field := by
  have hresult := EvenDOriginalQuotientMatchedR46.original_toral_A1_matched
    G.a G.M G.b G.hab G.Gamma G.sigma G.r G.hfieldOrder G.hspan G.k
    G.i G.e G.he G.graph G.hpoint G.psi G.F G.hfield G.hfixed G.hroot
    G.hgraphField G.leviRadical G.graphRadical G.hLevi G.hGraph G.hcentre G.houter
    G.j G.hi G.hft G.hqc G.haff G.hred G.hQuotient G.hOrbit G.Q G.T G.step
    G.hstep G.hImage G.p G.hp G.C G.hInt G.ell f hf hS2 hM2 chi G.hchi
    G.R G.series G.s G.d G.hSigned G.hseries G.hCovariance G.hGalois G.hComparison hBrauer
  have haction : (conjugationImage (EvenDOriginalAmbientFibreR44.normal G.a)).map
      (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv G.a).symm).toMonoidHom=
      fullAmbient chi := by
    change (conjugationAction (EvenDOriginalAmbientFibreR44.normal G.a)).range.map _ = _
    rw [← MonoidHom.range_comp]
    change (action G.a).range=fullAmbient chi
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      apply (Irr.automorphism_eq_self_iff _ chi).mpr
      intro n
      rw [action_apply,Irr.apply_conj,G.hchi]
    · intro hu
      obtain ⟨n,z,hu⟩ := hfull ⟨u,hu⟩
      refine ⟨⟨n,z⟩,?_⟩
      rw [action_eq]
      exact hu.symm
  rw [haction] at hresult
  obtain ⟨theta,ht,P,hP⟩ := hresult
  let beta0 := pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv
    G.a G.M G.b G.hab) theta
  have hseries : beta0 ∈ EvenDOriginalBranchFromNormalR47.originalSeries
      G.a G.M G.b G.hab G.series := ⟨theta,ht,rfl⟩
  let beta := pullbackIrr
    (EvenDOriginalConjugatedSeriesR46.lowerConjugation G.M M G.c G.hConj).symm beta0
  have hb : beta ∈ E := G.hSeriesTransport beta0 hseries
  have hfield : beta.field=theta.field := by
    simp only [beta,beta0,VirtualCentralizer.pullbackIrr_field]
  exact ⟨beta,hb,P,hP.trans hfield.symm⟩

end Feit.EvenDOriginalSingleGeometricMatchedR48
