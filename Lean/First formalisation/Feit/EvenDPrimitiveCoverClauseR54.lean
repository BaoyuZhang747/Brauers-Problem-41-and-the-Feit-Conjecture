import Feit.EvenDOriginalPrimitiveCharacterFactoryR54
import Feit.IrrSourceConditionAssemblyR54
import Feit.SourceConstituentConclusionAssemblyR6

/-! Exact cyclic proper-Levi character inputs on a prescribed group.
The data contains the literal retained theorem telescope, not a matched
pair or source-condition conclusion. Its cover clause constructs the
prescribed-character witness on the SAME finite universal cover. This is
one branch, not a classification or an all-character population theorem. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDPrimitiveCoverClauseR54
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open SelectorStabilizerGeometryR2 EvenDOriginalBranchEmbeddingR46
open EvenDOriginalCyclicLeviActorR50 EvenDOriginalCharacterRootR50
open EvenDOriginalPrimitiveOperatorContextR54

local instance {S : Type} [Group S] [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
local instance {S : Type} [Group S] [Finite S] (sigma : MulAut S) :
    Finite (S ⋊[(Subgroup.zpowers sigma).subtype] Subgroup.zpowers sigma) :=
  Finite.of_equiv (S × Subgroup.zpowers sigma) SemidirectProduct.equivProd.symm

/-- The exact original input telescope, indexed by this group and character.
The centreless, cyclic selected actor, proper Levi and positive period
conditions remain explicit; no other family branch is asserted here. -/
structure Data (S : Type) [Group S] [Finite S] (chi : Irr S) where
  k : Type
  [field_k : Field k]
  [closed_k : IsAlgClosed k]
  Gscheme : Grp (Over (Spec (CommRingCat.of k)))
  G0 : Type
  [group_G0 : Group G0]
  X : Type
  T : Type
  D : Type
  Q : Type
  Qstar : Type
  [group_T : Group T]
  [group_D : Group D]
  [group_Q : Group Q]
  [group_Qstar : Group Qstar]
  [action_X : MulAction (MulAut S) X]
  x : X
  M : Subgroup S
  lower : MulAction.stabilizer (MulAut S) x →* MulAut M
  dualLevi : X → Subgroup T
  i : D →* T
  s : T
  hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T)
  globalSeries : T → Set (Irr S)
  rationalSeries : T → Set (Irr M)
  phi : MulAut S
  phiStar : MulAut T
  hchi : chi∈globalSeries s
  hchiFixed : Irr.automorphism phi chi=chi
  hfieldCovariance : ∀ t psi, psi∈globalSeries t ↔
      Irr.automorphism phi psi∈globalSeries (phiStar t)
  hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹
  hdual : dualLevi (phi • x)=(dualLevi x).map phiStar.toMonoidHom
  hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ n : S, a=MulAut.conj n • b
  dualAction : MulAction.stabilizer (MulAut S) x → MulAut T
  hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut S) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom
  hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t)
  hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t)
  Fstar : T →* T
  hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t
  q : primalNormalizer (S := S) x →* Q
  hq : Function.Surjective q
  qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar
  duality : Q ≃* Qstar
  hrepresentative : ∀ n : primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹)
  hqker : q.ker=M.comap (primalNormalizer (S := S) x).subtype
  hqstar : Function.Surjective qstar
  hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype)
  hLeviInner : ∀ m : M,
      MulAut.conj (m : S)∈MulAction.stabilizer (MulAut S) x
  hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : S),hLeviInner m⟩=MulAut.conj m
  hnonempty : ∃ psi, psi∈rationalSeries s
  hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹
  F : MulAut G0
  f : MulAut G0
  r : ℕ
  hroot : f^(r + 1)=F
  e : S →* G0
  he : Function.Injective e
  hfixed : ∀ g : G0, F g=g ↔ ∃ v : S, e v=g
  hphi : ∀ v : S, e (phi v)=f (e v)
  primalLevi : X → Subgroup G0
  hLevi : ∀ v : S, e v∈primalLevi x ↔ v∈M
  hLeviAction : ∀ y : S,
      primalLevi ((MulAut.conj y*phi) • x)=
        (primalLevi x).map (MulAut.conj (e y)*f).toMonoidHom
  hFstable : (primalLevi x).map F.toMonoidHom=primalLevi x
  hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) F hFstable v)
  hLangRoot : Function.Surjective (fun v : G0 => v⁻¹*f v)
  houter : ∀ z : Subgroup.zpowers phi,
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1
  hLower : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ m : M, (lower a m : S)=a.val m
  O : Type
  [group_O : Group O]
  rho : O →* MulAut S
  hNormalForm : ∀ a : MulAut S, ∃ n : S, ∃ o : O,
      a=MulAut.conj n*rho o
  hSelected : ((automorphisms chi).comap rho).map rho=Subgroup.zpowers phi
  R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)
  sign : ℕ
  hUnique : ∃! beta : Irr M, beta∈rationalSeries s ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)
  hDLCovariance : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ beta, beta∈rationalSeries s → ∀ n,
      R (Irr.domainConjugate (lower a) beta).closureValue n=
        R beta.closureValue (a.val n)
  hGalois : ∀ beta, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n=tau (R beta.closureValue n)
  geometry : ∀ (y : S) (l : M)
      (hp : MulAut.conj ((l : S)*y)*phi∈pairStabilizer x lower (rationalSeries s))
      (hnorm : orderedNorm f (e (l : S)*e y) (r + 1)=1),
      (element G0 (e (l : S)*e y) f)^(r + 1)=element G0 1 F →
      Context k Gscheme
        (Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi)).subtype M
        (cyclicLower x M lower (rationalSeries s) _ hp)
        (cyclicLower_apply x M lower (rationalSeries s) _ hp hLower)
        r l y e phi f (rationalSeries s) R hnorm
  hproper : M≠⊤
  hcentre : Subgroup.center S=⊥
  hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H

/-- Construct a full-stabilizer pair by the retained original character
factory and the exact same-trace stabilizer identity. -/
theorem relation {S : Type} [Group S] [Finite S] {chi : Irr S}
    (data : Data S chi) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) := by
  letI := data.field_k
  letI := data.closed_k
  letI := data.group_G0
  letI := data.group_T
  letI := data.group_D
  letI := data.group_Q
  letI := data.group_Qstar
  letI := data.action_X
  letI := data.group_O
  obtain ⟨beta, hb, hs, hf, P, hrest⟩ :=
    EvenDOriginalPrimitiveOperatorContextR54.original_character_from_primitive_geometry
    data.k data.Gscheme data.x data.M data.lower data.dualLevi
    data.i data.s data.hcentral data.globalSeries data.rationalSeries data.phi
    data.phiStar chi data.hchi data.hchiFixed data.hfieldCovariance data.hpartition
    data.hdual data.hclasses data.dualAction data.hdualNormalizer data.hglobalCovariance data.hcovariance
    data.Fstar data.hrational data.q data.hq data.qstar data.duality
    data.hrepresentative data.hqker data.hqstar data.hqstarKer data.hLeviInner data.hLowerInner
    data.hnonempty data.hLowerPartition data.F data.f data.r data.hroot
    data.e data.he data.hfixed data.hphi data.primalLevi data.hLevi
    data.hLeviAction data.hFstable data.hLangLevi data.hLangRoot data.houter data.hLower
    data.rho data.hNormalForm data.hSelected data.R data.sign data.hUnique
    data.hDLCovariance data.hGalois data.geometry data.hproper data.hcentre data.hBrauer
  have h : fullAmbient chi = chi.realization.automorphismStabilizer :=
    SourceConstituentConclusionAssemblyR6.automorphisms_eq_realization_stabilizer chi
  rw [h] at P
  exact ⟨P⟩

/-- The exact source-condition clause for this prescribed ordinary character
on this actual cover. Nilpotence is retained in the source-condition
interface; the existing full-action restriction needs only inclusion. -/
theorem prescribed_cover_clause (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier)
    (data : Data cover.Carrier (Irr.ofOrdinary rho))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨P⟩ := relation data
  let P0 := IrrSourceConditionAssemblyR54.ordinaryFullOfIrr rho P
  exact ⟨TypeASourceTransportR43.restrictAction P0
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((rho.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

end Feit.EvenDPrimitiveCoverClauseR54
