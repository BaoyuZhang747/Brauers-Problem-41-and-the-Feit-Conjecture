import Feit.EvenDOriginalQuotientSourceR48
import Feit.CommonVirtualOriginalIntersectionR48

/-! Original full skew-Levi construction with its exact selected Levi
intersection exported. The raw quotient geometry constructs theta, virtual
and pairing internally. No chosen lower character or matched output is
assumed. The source's actual original Levi D.M is retained, with its literal
embedding in S and lower trace; any common-Levi conjugation is unnecessary
for this single full-actor route. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalFullGeometricLeviR48
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct
open CoprimeMultiplicitySourceGeometryR2
variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
  (D : EvenDOriginalQuotientSourceR48.Source chi H M R E s)
local instance : Finite (S ⋊[D.a] D.B) :=
  Finite.of_equiv (S × D.B) SemidirectProduct.equivProd.symm
local notation "N" => EvenDOriginalAmbientFibreR44.normal D.a
local notation "L" => EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab
local notation "ne" => EvenDOriginalAmbientFibreR44.normalEquiv D.a
local notation "me" => EvenDOriginalAmbientFibreR44.lowerNormalEquiv D.a D.M D.b D.hab

theorem original_full_geometric_Levi
    (hproper : D.M≠⊤)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val=MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    ∃ beta : Irr D.M,
      beta ∈ EvenDOriginalBranchFromNormalR47.originalSeries D.a D.M D.b D.hab D.series ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ f : D.M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (f m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  obtain ⟨theta,ht,hsigned,hfields,hinv,v,hv,hp⟩ :=
    EvenDOriginalQuotientVirtualR46.original_toral_A1_virtual
      D.a D.M D.b D.hab D.Gamma D.sigma D.r D.hfieldOrder D.hspan D.k
      D.i D.e D.he D.graph D.hpoint D.psi D.F D.hfield D.hfixed D.hroot
      D.hgraphField D.leviRadical D.graphRadical D.hLevi D.hGraph D.hcentre D.houter
      D.j D.hi D.hft D.hqc D.haff D.hred D.hQuotient D.hOrbit D.Q D.T D.step
      D.hstep D.hImage D.p D.hp D.C D.hInt D.ell chi D.hchi D.R D.series D.s D.d
      D.hSigned D.hseries D.hCovariance D.hGalois D.hComparison
  have htriv := EvenDOriginalVirtualMatchedR44.centralizer_eq_bot D.a D.hcentre D.houter
  have hC : VirtualDiagonalCentralizer.centralizer N≤L := by rw [htriv]; exact bot_le
  let e := EvenDTrialityCommonFibreR43.diagonalQuotientEquiv N L hC htriv
  let vq := pullbackVirtual e.symm v
  have hvq (x : VirtualDiagonalCentralizer.Quotient N L hC) :
      VirtualCharacter.character vq x∈theta.field := by
    change VirtualCharacter.character (pullbackVirtual e.symm v) x∈theta.field
    rw [pullbackVirtual_character]
    exact hv _
  have hpq : characterInnerProduct
      (fun x : N × (N).subgroupOf L => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N L hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N L hC) vq)
        (VirtualDiagonalCentralizer.normalProductInclusion N L x))
      (fun x => EvenDOriginalVirtualMatchedR44.upper D.a chi x.1 * star (theta x.2))=1 := by
    have heq (x : VirtualDiagonalCentralizer.Ambient N L) :
        VirtualCharacter.character
          (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N L hC)
            (VirtualDiagonalCentralizer.quotientMap_surjective N L hC) vq) x=
          VirtualCharacter.character v x := by
      rw [VirtualCharacter.character_inflate,pullbackVirtual_character]
      change VirtualCharacter.character v (e.symm (e x))=_
      rw [MulEquiv.symm_apply_apply]
    simpa only [heq] using hp
  obtain ⟨P0,f0,hcoord,hlow,hfield⟩ :=
    CommonVirtualOriginalIntersectionR48.exists_original_intersection N L
      (EvenDOriginalAmbientFibreR44.supplement D.a D.M D.b D.hab)
      (EvenDOriginalAmbientFibreR44.proper D.a D.M D.b D.hab hproper) hC
      (EvenDOriginalVirtualMatchedR44.upper D.a chi) theta
      (EvenDOriginalVirtualMatchedR44.upper_invariant D.a chi D.hchi)
      hinv hfields vq hvq hpq hBrauer
  have haction : (conjugationImage N).map (MulAut.congr (ne).symm).toMonoidHom=fullAmbient chi := by
    change (conjugationAction N).range.map _ = _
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
  let P := P0.originalCoordinates (ne).symm chi.realization (fullAmbient chi)
    (by intro n; simp only [Irr.realization_character,EvenDOriginalVirtualMatchedR44.upper,pullbackIrr_apply]) haction
  let beta := pullbackIrr me theta
  let em : D.M ≃* (N ⊓ L : Subgroup (S ⋊[D.a] D.B)) := (me).trans (intersectionEquiv N L)
  let f : D.M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient) := em.trans f0
  refine ⟨beta,⟨theta,ht,rfl⟩,P,f,?_,?_,?_⟩
  · intro m
    change (ne).symm (P0.normalEquiv ⟨(f0 (em m)).val,(f0 (em m)).property.1⟩)=(m : S)
    rw [hcoord]
    rfl
  · intro m
    change P0.pair.alpha.character (f0 (em m))=beta.realization.character m
    rw [hlow]
    simp only [em,beta,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,
      Irr.realization_character,pullbackIrr_apply]
  · change P0.pair.alpha.field=beta.field
    exact hfield.trans (VirtualCentralizer.pullbackIrr_field _ theta).symm

/-- The actual A1^3 order bound also covers toral/A1 original Levi types.
Both rational A1^3 forms have the same 2-part and so use this same caller. -/
theorem original_A1_cubed_Levi_full_stabilizer
    (f : ℕ) (hf : 0<f)
    (hS2 : (Nat.card S).factorization 2=12*f)
    (hM2 : (Nat.card D.M).factorization 2≤3*f)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val=MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    ∃ beta : Irr D.M,
      beta ∈ EvenDOriginalBranchFromNormalR47.originalSeries D.a D.M D.b D.hab D.series ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ e : D.M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(e m).val,(e m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (e m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  have hproper : D.M≠⊤ := by
    intro heq
    have hcard : Nat.card D.M=Nat.card S := by rw [heq,Subgroup.card_top]
    have hbound : 12*f≤3*f := by simpa only [hcard,hS2] using hM2
    omega
  exact original_full_geometric_Levi chi H M R E s D hproper hfull hBrauer

end Feit.EvenDOriginalFullGeometricLeviR48
