import Feit.TrialityOriginalGeometricPacketR57
import Feit.HomogeneousSkewOriginalPointCovarianceR8
import Feit.HomogeneousSkewOriginalSemidirectR8

/-! The complement of the SAME corrected original root acts by categorical
rotation on a product of the original group scheme. Forward powers of the
retained corrected positive endomorphism give its actual normal-point map.
The generator square, full complement covariance and fixedness are derived.
The bottom subgroup below is only the kernel in the cyclic-extension API;
it is not the original pair normalizer or a three-primary subgroup.
No positive Frobenius is promoted to a scheme automorphism. Actual radical,
quotient and cohomology source applications remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalGeometricActionR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityOriginalGeometricPacketR57
open CyclicEndomorphismFixedR8 (product)

private theorem cyclic_quotient_generates {A : Type} [Group A] (u : A) :
    Subgroup.zpowers (QuotientGroup.mk' (⊥ : Subgroup (Subgroup.zpowers u))
      (⟨u, Subgroup.mem_zpowers u⟩ : Subgroup.zpowers u))=⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  let e : (Subgroup.zpowers u) ⧸ (⊥ : Subgroup (Subgroup.zpowers u)) ≃*
      Subgroup.zpowers u := QuotientGroup.quotientBot
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (e x).property
  refine Subgroup.mem_zpowers_iff.mpr ⟨z, e.injective ?_⟩
  rw [map_zpow]
  change (⟨u, Subgroup.mem_zpowers u⟩ : Subgroup.zpowers u)^z=e x
  apply Subtype.ext
  exact hz

variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i=i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma^m=F}
  {hDomainG : FiniteModelSteinbergR11.Domain K k G sigma}
  [Fintype (fixedPoints k F)]
  {H : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG))}
  {theta : Irr (fixedPoints k FL)}
  (d : OriginalGeometricData k G L i sigma F FL tauL hFL y0
    (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
    H theta m)

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

local notation "a0" => fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
local notation "N" => normal a0
local notation "E" => (⊤ : Subgroup (Ambient a0 ⧸ N))
local notation "S0" => actualNormal N E
local notation "C0" => complement N E d.data.upper
local notation "alpha" => TrialityCoprimeOriginalComplementR45.action N E d.data.upper

private def cyclicGenerator : C0 := ⟨d.data.upper, Subgroup.mem_zpowers d.data.upper⟩
local notation "c0" => cyclicGenerator (hroot:=hroot) d
local notation "H0" => (⊥ : Subgroup C0)
local notation "K0" => (1 : H0 →* Aut G)

include d in
private theorem period_positive : 0 < m := by
  rw [← d.data.quotient_order]
  exact orderOf_pos _

private theorem generator_order : orderOf c0=m := by
  have hu : orderOf d.data.upper=m := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one d.data.upper_period) (by
      have hd := orderOf_map_dvd (preimageMap N E) d.data.upper
      rwa [d.data.quotient_order] at hd)
  exact (orderOf_injective (C0).subtype Subtype.val_injective c0).symm.trans hu

private theorem quotient_order : orderOf (QuotientGroup.mk' H0 c0)=m-1+1 := by
  have he := (QuotientGroup.quotientBot : C0 ⧸ H0 ≃* C0).orderOf_eq
    (QuotientGroup.mk' H0 c0)
  change orderOf c0=orderOf (QuotientGroup.mk' H0 c0) at he
  exact he.symm.trans ((generator_order (hroot:=hroot) d).trans
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (period_positive (hroot:=hroot) d))).symm)

private theorem quotient_generates :
    Subgroup.zpowers (QuotientGroup.mk' H0 c0)=⊤ :=
  cyclic_quotient_generates d.data.upper

private def normalPoint : S0 →* (base k ⟶ G.X) :=
  (fixedPoints k F).subtype.comp ((normalEquiv a0).symm.toMonoidHom.comp
    (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage N E)).toMonoidHom)
local notation "eta0" => normalPoint (K:=K) (k:=k) (G:=G)
  (sigma:=sigma) (F:=F) (m:=m) (hroot:=hroot) (hDomainG:=hDomainG)

/-- The actual corrected positive endomorphism retained by this packet. -/
def correctedEnd : End G := innerEnd k G (pointMap k i d.b.val*y0.val)*sigma

private theorem generator_point (n : S0) :
    eta0 n ≫ (correctedEnd (hroot:=hroot) d).hom.hom=eta0 (alpha c0 n) := by
  have hn : (SemidirectProduct.inl n.val.val.left : Ambient a0)=n.val.val := by
    apply SemidirectProduct.ext
    · rfl
    · exact n.property.symm
  have hc :
      (SemidirectProduct.inl ((fixedMap k i FL F hFL d.b*y0)*
        a0 n.val.val.left*(fixedMap k i FL F hFL d.b*y0)⁻¹) : Ambient a0)=
      (d.data.upper : Ambient a0)*SemidirectProduct.inl n.val.val.left*
        (d.data.upper : Ambient a0)⁻¹ := by
    rw [d.upper_word]
    exact RegularSemilinearExtensionR8.special_conjugation
      (MonoidHom.id (fixedPoints k F)) MulAut.conj
      (Subgroup.zpowers a0).subtype (Subgroup.zpowers a0).subtype
      Function.injective_id (fun _ _ => rfl) (fun _ _ => rfl)
      (⟨fixedMap k i FL F hFL d.b*y0, generatorAut a0⟩ : Ambient a0)
      n.val.val.left
  have he := congrArg (fun z : Ambient a0 => z.left.val)
    (hc.trans (congrArg (fun z : Ambient a0 =>
      (d.data.upper : Ambient a0)*z*(d.data.upper : Ambient a0)⁻¹) hn))
  change pointEnd k (innerEnd k G (pointMap k i d.b.val*y0.val))
    (pointEnd k sigma (eta0 n))=eta0 (alpha c0 n)
  exact (innerEnd_point k G (pointMap k i d.b.val*y0.val)
    (pointEnd k sigma (eta0 n))).trans he

private theorem kernel_point (h : H0) (n : S0) :
    eta0 n ≫ (K0 h).hom.hom.hom=eta0 (alpha h n) := by
  have hh : (h : C0)=1 := h.property
  change eta0 n ≫ 𝟙 G.X=eta0 (alpha h.val n)
  have hunit : alpha (1 : C0) n=n :=
    congrArg (fun e : MulAut S0 => e n) (map_one alpha)
  have he : alpha h.val n=n :=
    (congrArg (fun c : C0 => alpha c n) hh).trans hunit
  exact (Category.comp_id (eta0 n)).trans (congrArg eta0 he).symm

private theorem normal_fixed (n : S0) : eta0 n ≫ F.hom.hom=eta0 n :=
  n.val.val.left.property

private theorem corrected_power :
    (correctedEnd (hroot:=hroot) d)^(m-1+1)=F ≫ (K0 (CyclicQuotientActionExtension.powerElement H0 c0)).hom := by
  change (correctedEnd (hroot:=hroot) d)^(m-1+1)=F ≫ 𝟙 G
  rw [Category.comp_id, Nat.sub_add_cancel (Nat.succ_le_of_lt (period_positive (hroot:=hroot) d))]
  exact d.ambient_power

private theorem kernel_commutes (h : H0) :
    (K0 h).hom ≫ correctedEnd (hroot:=hroot) d=
      correctedEnd (hroot:=hroot) d ≫ (K0 (conjugationAction H0 c0 h)).hom := by
  change (𝟙 G) ≫ correctedEnd (hroot:=hroot) d=correctedEnd (hroot:=hroot) d ≫ 𝟙 G
  rw [Category.id_comp, Category.comp_id]

/-- Categorical rotation of the exact original corrected complement. -/
def actor : C0 →* Aut (product G (m-1+1)) :=
  CategoricalSkewAmbientActionR8.ambientAction G H0 c0 K0 (m-1)
    (quotient_order (hroot:=hroot) d) (quotient_generates (hroot:=hroot) d)

/-- The same finite normal points, sent to their forward-power tuples. -/
def point : S0 →* (base k ⟶ (product G (m-1+1)).X) :=
  HomogeneousSkewOriginalPointCovarianceR8.tuple k (m-1) G (correctedEnd (hroot:=hroot) d) eta0

/-- The actual complement generator acts by rotation with identity wrap. -/
theorem actor_generator :
    actor (hroot:=hroot) d ⟨d.data.upper, Subgroup.mem_zpowers d.data.upper⟩=
      CategoricalSkewRotationR8.rotation G (1 : Aut G) (m-1) :=
  CategoricalSkewAmbientActionR8.ambient_generator G H0 c0 K0 (m-1)
    (quotient_order (hroot:=hroot) d) (quotient_generates (hroot:=hroot) d)

/-- Full complement covariance follows from the derived generator square. -/
theorem point_covariance (c : C0) (n : S0) :
    point (hroot:=hroot) d n ≫ (actor (hroot:=hroot) d c).hom.hom.hom=point (hroot:=hroot) d (alpha c n) :=
  HomogeneousSkewOriginalPointCovarianceR8.covariance k (m-1) G (correctedEnd (hroot:=hroot) d)
    eta0 alpha H0 c0 K0 (quotient_order (hroot:=hroot) d) (quotient_generates (hroot:=hroot) d)
    (kernel_point (hroot:=hroot) d) (generator_point (hroot:=hroot) d) c n

/-- The tuple lies in the fixed subgroup of the actual skew endomorphism. -/
theorem point_fixed (n : S0) :
    point (hroot:=hroot) d n ≫ (SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G)
      (correctedEnd (hroot:=hroot) d) (m-1+1)).hom.hom=point (hroot:=hroot) d n :=
  HomogeneousSkewOriginalSemidirectR8.tuple_fixed k H0 c0 K0 (m-1)
    (correctedEnd (hroot:=hroot) d) eta0 F (normal_fixed (hroot:=hroot)) (corrected_power (hroot:=hroot) d) n

/-- The constructed scheme automorphisms commute with the skew endomorphism. -/
theorem actor_commutes (c : C0) :
    (actor (hroot:=hroot) d c).hom ≫ SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G)
      (correctedEnd (hroot:=hroot) d) (m-1+1)=
    SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G) (correctedEnd (hroot:=hroot) d) (m-1+1) ≫
      (actor (hroot:=hroot) d c).hom :=
  CategoricalSkewAmbientCommutationR8.ambient_commutes G H0 c0 K0 (m-1)
    (quotient_order (hroot:=hroot) d) (quotient_generates (hroot:=hroot) d) (correctedEnd (hroot:=hroot) d) (kernel_commutes (hroot:=hroot) d) c

end Feit.TrialityOriginalGeometricActionR57
