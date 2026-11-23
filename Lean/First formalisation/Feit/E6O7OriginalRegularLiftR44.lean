import Feit.E6O7OriginalFieldCorrectionR44
import Feit.LangFixedTransporterR3

/-! The actual adjoint correction is lifted to the fixed regular group.
The retained fixed-transporter theorem is used for the regular group's
quotient action on adjoint points. Its stabilizer is the actual central
kernel, where connected-centre Lang is the precise cited input. Fixed-point
surjectivity of the regular projection is a conclusion, not an assumption.
Frobenius is a bijection on algebraically closed points here; no inverse
group-scheme Frobenius is constructed. The final theorem consumes the SAME
h/n_w adjoint correction from the native O7 producer.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalRegularLiftR44
open LangFixedTransporterR3 AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8

theorem exists_regular_fixed_lift
    {V D : Type} [Group V] [Group D]
    (projection : V →* D) (hprojection : Function.Surjective projection)
    (Freg : MulAut V) (Fad : MulAut D)
    (hF : ∀ v, projection (Freg v) = Fad (projection v))
    (hLang : ∀ z : V, z ∈ projection.ker →
      ∃ c : V, c ∈ projection.ker ∧ c⁻¹ * Freg c = z)
    (d : D) (hd : Fad d = d) :
    ∃ v : fixedSubgroup Freg, projection v.val = d := by
  letI : MulAction V D := {
    smul := fun v x => projection v * x
    one_smul := fun x => by
      change projection 1 * x = x
      rw [map_one, one_mul]
    mul_smul := fun v w x => by
      change projection (v * w) * x = projection v * (projection w * x)
      rw [map_mul, mul_assoc]
  }
  have hcompat : ∀ v : V, ∀ x : D,
      Fad (v • x) = Freg v • Fad x := by
    intro v x
    change Fad (projection v * x) = projection (Freg v) * Fad x
    rw [map_mul, hF]
  have hone : Fad.toEquiv (1 : D) = 1 := map_one Fad
  have hstab : Function.Surjective
      (lang (stabilizerAut Freg Fad.toEquiv hcompat (1 : D) hone)) := by
    intro z
    have hz : z.val ∈ projection.ker := by
      change projection z.val = 1
      have he := MulAction.mem_stabilizer_iff.mp z.property
      change projection z.val * 1 = 1 at he
      simpa only [mul_one] using he
    obtain ⟨c, hc, he⟩ := hLang z.val hz
    have hc' : c ∈ MulAction.stabilizer V (1 : D) := by
      apply MulAction.mem_stabilizer_iff.mpr
      change projection c * 1 = 1
      exact (mul_one _).trans hc
    refine ⟨⟨c, hc'⟩, Subtype.ext ?_⟩
    exact he
  obtain ⟨g, hg⟩ := hprojection d
  have hgd : g • (1 : D) = d := by
    change projection g * 1 = d
    simpa only [mul_one] using hg
  obtain ⟨v, hv⟩ := exists_fixed_transporter Freg Fad.toEquiv hcompat (1 : D) hone
    d hd g hgd hstab
  refine ⟨v, ?_⟩
  change projection v.val * 1 = d at hv
  simpa only [mul_one] using hv

theorem exists_original_regular_lift
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    (phi : End G) (gamma : Aut G) (w h : base k ⟶ G.X) (m : ℕ)
    (hroot : ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi))^m = phi^m)
    (hgraph : Commute ((Aut.toEnd G) gamma)
      ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi)))
    (hphi : Commute ((Aut.toEnd G) gamma) phi)
    {D V : Type} [Group D] [Group V]
    (q : (base k ⟶ G.X) →* D) (hq : Function.Surjective q)
    (Fad : MulAut D) (phid : D →* D)
    (hqF : ∀ x, q (pointEnd k ((Aut.toEnd G) gamma * phi^m) x) = Fad (q x))
    (hqphi : ∀ x, q (pointEnd k phi x) = phid (q x))
    (hcenter : Subgroup.center D = ⊥)
    (hsurj : Function.Surjective (Fad.toMonoidHom.comp phid))
    (projection : V →* D) (hprojection : Function.Surjective projection)
    (Freg : MulAut V) (hF : ∀ v, projection (Freg v) = Fad (projection v))
    (hLang : ∀ z : V, z ∈ projection.ker →
      ∃ c : V, c ∈ projection.ker ∧ c⁻¹ * Freg c = z) :
    ∃ v : fixedSubgroup Freg,
      projection v.val = q (E6O7OriginalFieldCorrectionR44.correction k G phi w h) := by
  have hu := E6O7OriginalFieldCorrectionR44.adjoint_correction_fixed
    k G phi gamma w h m hroot hgraph hphi q hq Fad.toMonoidHom phid
    hqF hqphi hcenter hsurj
  exact exists_regular_fixed_lift projection hprojection Freg Fad hF hLang _ hu

end Feit.E6O7OriginalRegularLiftR44
