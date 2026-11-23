import Feit.EvenDOriginalPairLiftR50

/-! Initial original D4 lift, selected from the SAME ordinary character.
Ordinary-series covariance and partition turn its actual field/graph
fixation into rational conjugacy of the dual parameter. The full geometric
centralizer transports that conjugacy to the actual dual Levi, and the
published rational-Levi class correspondence reflects it to the original
finite point group. Thus the initial correcting g is constructed, rather
than supplied. S denotes that literal reductive fixed-point group here;
an application to a simple image must retain its exact point-map/action
transport. No finite subgroup normalizer classification is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGeometricLiftR50

/-- Universal ordinary series transport and partition, applied to the
same fixed ambient character, supply the rational parameter conjugator. -/
theorem original_parameter_conjugator
    {S T D : Type} [Group S] [Group T] [Group D]
    (i : D →* T) (series : T → Set (Irr S))
    (phi : MulAut S) (phiStar : MulAut T) (s : T) (chi : Irr S)
    (hchi : chi∈series s) (hfixed : Irr.automorphism phi chi=chi)
    (hcovariance : ∀ t psi, psi∈series t ↔
      Irr.automorphism phi psi∈series (phiStar t))
    (hpartition : ∀ t u, (∃ psi, psi∈series t ∧ psi∈series u) →
      ∃ d : D, t=i d*u*(i d)⁻¹) :
    ∃ d : D, phiStar s=i d*s*(i d)⁻¹ := by
  have ht := (hcovariance s chi).mp hchi
  rw [hfixed] at ht
  exact hpartition (phiStar s) s ⟨chi,ht,hchi⟩

private theorem centralizer_transport
    {T : Type} [Group T] (a : MulAut T) (s : T) :
    (Subgroup.centralizer ({s} : Set T)).map a.toMonoidHom=
      Subgroup.centralizer ({a s} : Set T) := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change a u*a s=a s*a u
    simpa only [map_mul] using congrArg a (Subgroup.mem_centralizer_singleton_iff.mp hu)
  · intro ht
    refine ⟨a.symm t,?_,a.apply_symm_apply t⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply a.injective
    simp only [map_mul,MulEquiv.apply_symm_apply]
    exact Subgroup.mem_centralizer_singleton_iff.mp ht

/-- The initial rational g is selected using the same rational-Levi class
correspondence, not assumed as an original source outcome. -/
theorem exists_original_geometric_lift
    {S X T D : Type} [Group S] [Group T] [Group D]
    [MulAction (MulAut S) X]
    (x : X) (dualLevi : X → Subgroup T)
    (i : D →* T) (series : T → Set (Irr S))
    (phi : MulAut S) (phiStar : MulAut T) (s : T) (chi : Irr S)
    (hchi : chi∈series s) (hfixed : Irr.automorphism phi chi=chi)
    (hcovariance : ∀ t psi, psi∈series t ↔
      Irr.automorphism phi psi∈series (phiStar t))
    (hpartition : ∀ t u, (∃ psi, psi∈series t ∧ psi∈series u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (hdual : dualLevi (phi • x)=(dualLevi x).map phiStar.toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ n : S, a=MulAut.conj n • b) :
    ∃ (d : D) (g : S), phiStar s=i d*s*(i d)⁻¹ ∧
      MulAut.conj g*phi∈MulAction.stabilizer (MulAut S) x := by
  obtain ⟨d,hd⟩ := original_parameter_conjugator i series phi phiStar s chi
    hchi hfixed hcovariance hpartition
  have hLevi : dualLevi (phi • x)=
      (dualLevi x).map (MulAut.conj (i d)).toMonoidHom := by
    rw [hdual,hcentral,centralizer_transport,centralizer_transport]
    exact congrArg (fun t : T => Subgroup.centralizer ({t} : Set T)) hd
  obtain ⟨n,hn⟩ := hclasses (phi • x) x ⟨d,hLevi⟩
  refine ⟨d,n⁻¹,hd,?_⟩
  apply MulAction.mem_stabilizer_iff.mpr
  rw [mul_smul,hn,map_inv,inv_smul_smul]

set_option pp.maxSteps 20000 in
#check original_parameter_conjugator
set_option pp.maxSteps 20000 in
#check exists_original_geometric_lift
end Feit.EvenDOriginalGeometricLiftR50
