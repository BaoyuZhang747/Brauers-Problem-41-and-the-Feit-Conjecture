import Feit.SplitDOriginalFieldFactorR38
import Feit.E6GraphPreimageTransportR38
import Feit.E6SplitSameExtensionR38

/-! The SAME original E6 split upper is normalized on the literal field
and graph preimages. The graph source extension is only K-valued, allowing
the quadratic and cubic cases. The field extension/return is an internal
HC theorem output, eliminated in the subsequent original-source caller.
One arbitrary initial Malle extension is twisted once before all sigma. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentSplitProductUpperR46
open CharacterExtensions


private theorem factor_coordinates {Q F G : Type*} [Group Q] [Group F] [Group G]
    (E1 E2 : Subgroup Q) (e0 : Q ≃* F × G)
    (a : F ≃* E1) (b : G ≃* E2)
    (ha : ∀ z, (a z : Q) = e0.symm (z,1))
    (hb : ∀ z, (b z : Q) = e0.symm (1,z)) :
    ∃ e : Q ≃* E1 × E2,
      (∀ v : E1, e (v : Q) = (v,1)) ∧
      (∀ v : E2, e (v : Q) = (1,v)) := by
  let e : Q ≃* E1 × E2 := e0.trans (MulEquiv.prodCongr a b)
  refine ⟨e,?_,?_⟩
  · intro v
    obtain ⟨z,rfl⟩ := a.surjective v
    change (a (e0 (a z : Q)).1,b (e0 (a z : Q)).2) = (a z,1)
    rw [ha,e0.apply_symm_apply,map_one]
  · intro v
    obtain ⟨z,rfl⟩ := b.surjective v
    change (a (e0 (b z : Q)).1,b (e0 (b z : Q)).2) = (1,b z)
    rw [hb,e0.apply_symm_apply,map_one]

variable {G Gamma A : Type*} [Group G] [Finite G]
  [Group Gamma] [Finite Gamma] [Group A] [Finite A]
  (phi : MulAut G)
  (rho : Subgroup.zpowers phi × Gamma →* MulAut G)
  (hfield : ∀ z : Subgroup.zpowers phi, rho (z,1) = (z : MulAut G))
  (E : G ⋊[rho] (Subgroup.zpowers phi × Gamma) ≃* A)

local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "D" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i1" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0))
  (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers phi)) (1 : Subgroup.zpowers phi →* Gamma))
local notation "i2" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0))
  (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers phi) (MonoidHom.id Gamma))
local notation "E1" => MonoidHom.range i1
local notation "E2" => MonoidHom.range i2
local notation "rhoG" => MonoidHom.comp rho
  (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers phi) (MonoidHom.id Gamma))

include hfield in
/-- A single normalized X has the HC alpha return and graph return one. -/
theorem from_constructed_field_upper
    (chi : Irr G) (theta : Irr D)
    (htheta : ∀ d : D, theta d = chi (E.symm (d : A)).left)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hthetaK : theta.field ≤ K) (alpha : cyclotomicClosureˣ)
    (X0 : CharacterExtensions D theta)
    (ZG : Irr (G ⋊[rhoG] Gamma)) (hZGfield : ZG.field ≤ K)
    (hZG : ∀ g : G, ZG (SemidirectProduct.inl g) = chi g)
    (Z : Irr (CyclicAutomorphismAmbient.Ambient phi))
    (hZ : ∀ g, Z (SemidirectProduct.inl g) = chi g)
    (hAmbient : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phi))
    (hA : BrauerRealisationInput A)
    (hB1 : BrauerRealisationInput (quotientPreimage D E1))
    (hB2 : BrauerRealisationInput (quotientPreimage D E2))
    (hreturns : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : CyclicAutomorphismAmbient.Ambient phi ⧸
          CyclicAutomorphismAmbient.normal phi →* ℂˣ,
        Irr.galoisConjugate hAmbient sigma.val Z =
          Z.twist (ell.comp (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((sigma.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ X : CharacterExtensions D theta,
      ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : A ⧸ D →* ℂˣ,
          Irr.galoisConjugate hA sigma.val X.val = X.val.twist (ell.comp (QuotientGroup.mk' D)) ∧
          ell (QuotientGroup.mk' D (E ⟨1,(CyclicAutomorphismAmbient.generatorAut phi,1)⟩)) =
            CyclotomicKummerCocycle.complexRatio alpha sigma.val ∧
          ∀ g : Gamma, ell (QuotientGroup.mk' D (E ⟨1,(1,g)⟩)) = 1 := by
  classical
  obtain ⟨a,eF,ha,hEF,Y1,hY1,ell1,hReturn1,hValue1⟩ :=
    SplitDOriginalFieldFactorR38.field_factor_extension phi rho hfield E
      chi theta htheta Z hZ K hK hthetaK alpha hAmbient hB1 hreturns
  obtain ⟨eG,hEG,Y2,hY2,hY2field,hY2K⟩ :=
    E6GraphPreimageTransportR38.exists_same_graph_extension rho E
      chi theta htheta K ZG hZGfield hZG
  have hi2 : Function.Injective (i2) := by
    apply (e0).symm.injective.comp
    intro g h he
    exact congrArg Prod.snd he
  let b : Gamma ≃* E2 := MonoidHom.ofInjective hi2
  have hb (g : Gamma) : (b g : A ⧸ D) = (e0).symm (1,g) := rfl
  obtain ⟨e,he1,he2⟩ := factor_coordinates E1 E2 (e0) a b ha hb
  have hFieldReturn (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
      ∃ eta : E1 →* ℂˣ,
        Irr.galoisConjugate hB1 sigma.val Y1.val =
          (eta.comp (preimageQuotientEquiv D E1).toMonoidHom • Y1).val ∧
        eta (a (CyclicAutomorphismAmbient.generatorAut phi)) =
          CyclotomicKummerCocycle.complexRatio alpha sigma.val := by
    exact ⟨ell1 sigma,congrArg Subtype.val (hReturn1 sigma),hValue1 sigma⟩
  obtain ⟨X,hRestr1,hRestr2,hAll⟩ := E6SplitSameExtensionR38.exists_same_extension
    D theta E1 E2 e he1 he2 X0 Y1 Y2 K hK hthetaK hY2K hA hB1 hB2
    (a (CyclicAutomorphismAmbient.generatorAut phi))
    (fun sigma => CyclotomicKummerCocycle.complexRatio alpha sigma.val) hFieldReturn
  refine ⟨X,?_⟩
  intro sigma
  obtain ⟨ell,hXell,hPhi,hGraph⟩ := hAll sigma
  have hPhiPoint : (a (CyclicAutomorphismAmbient.generatorAut phi) : A ⧸ D) =
      QuotientGroup.mk' D (E ⟨1,(CyclicAutomorphismAmbient.generatorAut phi,1)⟩) := by
    apply (e0).injective
    rw [ha,(e0).apply_symm_apply]
    change _ = (E.symm (E ⟨1,(CyclicAutomorphismAmbient.generatorAut phi,1)⟩)).right
    rw [E.symm_apply_apply]
  refine ⟨ell,hXell,?_,?_⟩
  · rw [← hPhiPoint]
    exact hPhi
  · intro g
    have he : (b g : A ⧸ D) = QuotientGroup.mk' D (E ⟨1,(1,g)⟩) := by
      apply (e0).injective
      rw [hb,(e0).apply_symm_apply]
      change _ = (E.symm (E ⟨1,(1,g)⟩)).right
      rw [E.symm_apply_apply]
    rw [← he]
    exact hGraph (b g)

end Feit.E6UnipotentSplitProductUpperR46
