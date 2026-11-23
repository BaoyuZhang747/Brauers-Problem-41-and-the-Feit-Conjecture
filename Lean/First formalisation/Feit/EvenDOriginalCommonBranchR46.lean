import Feit.EvenDOriginalCommonSeriesR46

/-! Package the actual original branch outputs, then derive their common
ambient inputs. Geometry records the original action, chosen conjugator and
normalizer containment. Ordinary source clauses range over the original
series; the original virtual character is the output of the retained tensor
or normal-only BDR construction. No transported character equality, common
virtual character or matched pair is stored as an input. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonBranchR46
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct VirtualDiagonalCentralizer

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)

local instance branchAmbientFinite {B : Type} [Group B] [Finite B]
    (a : B →* MulAut S) : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

/-- The original finite branch and its previously constructed virtual
character. The ordinary covariance is uniform over the original series. -/
structure Branch (B : Type) [Group B] [Finite B] where
  a : B →* MulAut S
  M0 : Subgroup S
  b : B →* MulAut M0
  hab : ∀ z m, (b z m : S)=a z m
  hchi : ∀ z g, chi (a z g)=chi g
  c : S
  hConj : M0.map (MulAut.conj c).toMonoidHom=M
  houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1
  hLH : (EvenDOriginalAmbientFibreR44.lower a M0 b hab).map (embedding a chi hchi c) ≤ H
  R0 : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)
  E0 : Set (Irr M0)
  theta0 : Irr M0
  hTheta : theta0 ∈ E0
  s0 : ℕ
  hSign : (-1 : cyclotomicClosure)^s0=(-1 : cyclotomicClosure)^s
  hSeries : ∀ beta : Irr M0, beta ∈ E0 →
    pullbackIrr (EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 M c hConj).symm beta ∈ E
  hCovariance : ∀ beta : Irr M0, beta ∈ E0 → ∀ g : S,
    R (fun m => beta.closureValue
      ((EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 M c hConj).symm m)) g=
      R0 beta.closureValue (c⁻¹*g*c)
  hOriginal : ∀ g, chi g=((-1 : cyclotomicClosure)^s0 * R0 theta0.closureValue g : ℂ)
  virtual : VirtualCharacter (VirtualDiagonalCentralizer.Ambient
    (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M0 b hab))
  values : ∀ z, VirtualCharacter.character virtual z ∈
    (pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M0 b hab).symm theta0).field
  pairing : characterInnerProduct
    (fun x : (EvenDOriginalAmbientFibreR44.normal a) ×
      (EvenDOriginalAmbientFibreR44.normal a).subgroupOf (EvenDOriginalAmbientFibreR44.lower a M0 b hab) =>
      VirtualCharacter.character virtual (normalProductInclusion _ _ x))
    (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 *
      star (pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M0 b hab).symm theta0 x.2))=1

variable {B : Type} [Group B] [Finite B]
  (P : Branch chi H M R E s B)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)

def lower : Subgroup (fullAmbient chi) :=
  (EvenDOriginalAmbientFibreR44.lower P.a P.M0 P.b P.hab).map (embedding P.a chi P.hchi P.c)

theorem lower_le : lower chi H M R E s P ≤ H := P.hLH

include hM in
theorem contains_normal : fullNormal chi ⊓ H ≤ lower chi H M R E s P :=
  EvenDOriginalCommonLowerR46.original_branch_contains_normal chi H M hM
    P.a P.M0 P.b P.hab P.hchi P.c P.hConj

def theta : Irr ((fullNormal chi).subgroupOf (lower chi H M R E s P)) :=
  pullbackIrr (EvenDOriginalEmbeddedFibreR46.lowerNormalEquiv
    (EvenDOriginalAmbientFibreR44.normal P.a)
    (EvenDOriginalAmbientFibreR44.lower P.a P.M0 P.b P.hab) (fullNormal chi)
    (embedding P.a chi P.hchi P.c)
    (embedding_injective P.a chi P.hchi P.c hcentre P.houter)
    (original_normal_image P.a chi P.hchi P.c)).symm
    (pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv P.a P.M0 P.b P.hab).symm P.theta0)

/-- Exact original geometry and ordinary source clauses produce the two
common-series clauses that the full-triality endpoint needs. -/
theorem source :
    let beta := pullbackIrr (EvenDOriginalCommonFibreTransportR46.normalEquiv
      (fullNormal chi) H (lower chi H M R E s P) P.hLH
      (contains_normal chi H M R E s P hM)).symm (theta chi H M R E s P hcentre)
    beta ∈ EvenDOriginalCommonSeriesR46.series chi H M hM hcentre E ∧
      ∀ n, EvenDOriginalCommonNormalR46.upper chi hcentre n=
        ((-1 : cyclotomicClosure)^s *
          EvenDOriginalCommonSeriesR46.operator chi H M hM hcentre R beta.closureValue n : ℂ) :=
  EvenDOriginalCommonSeriesR46.original_branch_source chi H M hM hcentre
    P.a P.M0 P.b P.hab P.hchi P.c P.hConj P.houter P.hLH
    P.R0 R P.E0 E P.theta0 P.hTheta P.s0 s P.hSign P.hSeries P.hCovariance P.hOriginal

/-- The SAME original virtual character reaches the common ambient fibre,
with the SAME global upper character, value field and coefficient one. -/
theorem exists_virtual :
    ∃ w : VirtualCharacter (VirtualDiagonalCentralizer.Ambient
        (fullNormal chi) (lower chi H M R E s P)),
      (∀ z, VirtualCharacter.character w z ∈ (theta chi H M R E s P hcentre).field) ∧
      characterInnerProduct
        (fun x : (fullNormal chi) × (fullNormal chi).subgroupOf (lower chi H M R E s P) =>
          VirtualCharacter.character w (normalProductInclusion _ _ x))
        (fun x => EvenDOriginalCommonNormalR46.upper chi hcentre x.1 *
          star (theta chi H M R E s P hcentre x.2))=1 := by
  obtain ⟨w,hw,hp⟩ := EvenDOriginalEmbeddedFibreR46.exists_embedded_virtual
    (EvenDOriginalAmbientFibreR44.normal P.a)
    (EvenDOriginalAmbientFibreR44.lower P.a P.M0 P.b P.hab) (fullNormal chi)
    (embedding P.a chi P.hchi P.c)
    (embedding_injective P.a chi P.hchi P.c hcentre P.houter)
    (original_normal_image P.a chi P.hchi P.c)
    (EvenDOriginalVirtualMatchedR44.upper P.a chi)
    (pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv P.a P.M0 P.b P.hab).symm P.theta0)
    P.virtual P.values P.pairing
  rw [EvenDOriginalCommonNormalR46.original_upper_transport
    chi P.a P.hchi P.c hcentre P.houter] at hp
  exact ⟨w,hw,hp⟩

include hcentre in
/-- The full stabilizer acts faithfully on the original normal S. This is
an immediate consequence of the actual conjugation coordinate identity. -/
theorem full_centralizer_trivial : centralizer (fullNormal chi)=⊥ := by
  apply le_bot_iff.mp
  intro f hf
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  ext g
  have he : conjugationAction (fullNormal chi) f
      (EvenDOriginalCommonNormalR46.normalEquiv chi hcentre g)=
      EvenDOriginalCommonNormalR46.normalEquiv chi hcentre g := by
    apply Subtype.ext
    change f * inner chi g * f⁻¹=inner chi g
    have hc := Subgroup.mem_centralizer_iff.mp hf (inner chi g) ⟨g,rfl⟩
    rw [← hc,mul_inv_cancel_right]
  rw [EvenDOriginalCommonNormalR46.normal_conjugation] at he
  exact (EvenDOriginalCommonNormalR46.normalEquiv chi hcentre).injective he

end Feit.EvenDOriginalCommonBranchR46
