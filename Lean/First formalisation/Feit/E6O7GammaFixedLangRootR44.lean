import Feit.GroupSchemeLangConjugateR12

/-! Original O7: the SAME Lang witness in the connected gamma-fixed group
transports the inverse pinned word and preserves gamma. Lang surjectivity
on that actual fixed group is the precise published input. The ambient
Lang equation, scheme conjugacy, corrected root and graph commutation are
derived here. No inverse Frobenius, point-density argument or homomorphic
Weyl-group section is used. The selected Levi/series must subsequently be
transported with this witness; this module does not identify them by fiat.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7GammaFixedLangRootR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeLangConjugateR12

variable (k : Type) [Field k]
  (G M : Grp (Over (Spec (CommRingCat.of k)))) (iM : M ⟶ G)

def points : (base k ⟶ M.X) →* (base k ⟶ G.X) :=
  pushedPoints k iM (MonoidHom.id _)

theorem points_graph_fixed (gamma : Aut G) (hgamma : iM ≫ gamma.hom = iM)
    (x : base k ⟶ M.X) : pointAut k gamma (points k G M iM x) = points k G M iM x := by
  have h := congrArg (fun f : M ⟶ G => f.hom.hom) hgamma
  change iM.hom.hom ≫ gamma.hom.hom.hom = iM.hom.hom at h
  change (x ≫ iM.hom.hom) ≫ gamma.hom.hom.hom = x ≫ iM.hom.hom
  rw [Category.assoc, h]

theorem points_frobenius (F : End G) (FM : End M) (hF : iM ≫ F = FM ≫ iM)
    (x : base k ⟶ M.X) :
    pointEnd k F (points k G M iM x) = points k G M iM (pointEnd k FM x) := by
  have h := congrArg (fun f : M ⟶ G => f.hom.hom) hF
  change iM.hom.hom ≫ F.hom.hom = FM.hom.hom ≫ iM.hom.hom at h
  change (x ≫ iM.hom.hom) ≫ F.hom.hom = (x ≫ FM.hom.hom) ≫ iM.hom.hom
  simp only [Category.assoc, h]

theorem fixed_group_lang (F : End G) (FM : End M) (hF : iM ≫ F = FM ≫ iM)
    (gamma : Aut G) (hgamma : iM ≫ gamma.hom = iM)
    (hLang : Function.Surjective (fun x : base k ⟶ M.X => x⁻¹ * pointEnd k FM x))
    (w : base k ⟶ M.X) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k F h = points k G M iM w ∧ pointAut k gamma h = h := by
  obtain ⟨h, hh⟩ := hLang w
  change h⁻¹ * pointEnd k FM h = w at hh
  refine ⟨points k G M iM h, ?_, points_graph_fixed k G M iM gamma hgamma h⟩
  rw [points_frobenius k G M iM F FM hF, ← map_inv, ← map_mul, hh]

theorem fixed_word_power (phi : End G) (w : base k ⟶ G.X)
    (hw : pointEnd k phi w = w) (m : ℕ) :
    (innerEnd k G w⁻¹ * phi)^m = innerEnd k G (w⁻¹^m) * phi^m := by
  have hc : Commute (innerEnd k G w⁻¹) phi := by
    change innerEnd k G w⁻¹ * phi = phi * innerEnd k G w⁻¹
    symm
    simpa only [map_inv, hw] using innerEnd_natural k G phi w⁻¹
  rw [hc.mul_pow, ← map_pow]

theorem graph_inner_commute (gamma : Aut G) (x : base k ⟶ G.X)
    (hx : pointAut k gamma x = x) :
    Commute ((Aut.toEnd G) gamma) (innerEnd k G x) := by
  change (Aut.toEnd G) gamma * innerEnd k G x = innerEnd k G x * (Aut.toEnd G) gamma
  have h := innerEnd_natural k G ((Aut.toEnd G) gamma) x
  change (Aut.toEnd G) gamma * innerEnd k G x =
    innerEnd k G (pointAut k gamma x) * (Aut.toEnd G) gamma at h
  simpa only [hx] using h

/-- Corrected root and graph action use ONE actual fixed-group Lang witness. -/
theorem exists_corrected_root (phi : End G) (m : ℕ)
    (FM : End M) (hFM : iM ≫ phi^m = FM ≫ iM)
    (gamma : Aut G) (hgamma : iM ≫ gamma.hom = iM)
    (hcomm : Commute ((Aut.toEnd G) gamma) phi)
    (hLang : Function.Surjective (fun x : base k ⟶ M.X => x⁻¹ * pointEnd k FM x))
    (w : base k ⟶ M.X) (hw : pointEnd k phi (points k G M iM w) = points k G M iM w) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k (phi^m) h = (points k G M iM w)⁻¹^m ∧
      pointAut k gamma h = h ∧
      ((innerHom k G h).conj (innerEnd k G (points k G M iM w)⁻¹ * phi))^m = phi^m ∧
      Commute ((innerHom k G h).conj (innerEnd k G (points k G M iM w)⁻¹ * phi))
        ((Aut.toEnd G) gamma) := by
  obtain ⟨h, hh, hhgamma⟩ := fixed_group_lang k G M iM (phi^m) FM hFM
    gamma hgamma hLang (w⁻¹^m)
  rw [map_pow, map_inv] at hh
  let psi := innerEnd k G (points k G M iM w)⁻¹ * phi
  have hpower : psi^m = innerEnd k G ((points k G M iM w)⁻¹^m) * phi^m :=
    fixed_word_power k G phi (points k G M iM w) hw m
  have hlang := lang_conjugate k G (phi^m) ((points k G M iM w)⁻¹^m) h hh
  have hroot : ((innerHom k G h).conj psi)^m = phi^m := by
    rw [← Iso.conj_pow, hpower, ← hlang, Iso.self_symm_conj]
  have hwgamma : pointAut k gamma (points k G M iM w)⁻¹ = (points k G M iM w)⁻¹ := by
    rw [map_inv, points_graph_fixed k G M iM gamma hgamma w]
  have hpsigamma : Commute ((Aut.toEnd G) gamma) psi :=
    (graph_inner_commute k G gamma _ hwgamma).mul_right hcomm
  have hhigamma : pointAut k gamma h⁻¹ = h⁻¹ := by rw [map_inv, hhgamma]
  have hconj : (innerHom k G h).conj psi =
      innerEnd k G h * psi * innerEnd k G h⁻¹ := by
    rw [Iso.conj_apply]
    change (innerHom k G h).inv ≫ psi ≫ (innerHom k G h).hom =
      (innerHom k G h⁻¹).hom ≫ (psi ≫ (innerHom k G h).hom)
    simp only [map_inv, Aut.Aut_inv_def, Iso.symm_hom]
  refine ⟨h, hh, hhgamma, hroot, ?_⟩
  change Commute ((innerHom k G h).conj psi) ((Aut.toEnd G) gamma)
  rw [hconj]
  exact (((graph_inner_commute k G gamma h hhgamma).mul_right hpsigamma).mul_right
    (graph_inner_commute k G gamma h⁻¹ hhigamma)).symm

/-- The registered universal Lang input is instantiated on the SAME actual
connected fixed group and its finite-field endomorphism certificate. -/
theorem exists_corrected_root_of_domain
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (phi : End G) (m : ℕ) (FM : End M)
    (hDomain : FiniteModelSteinbergR11.Domain K k M FM)
    (hFM : iM ≫ phi^m = FM ≫ iM)
    (gamma : Aut G) (hgamma : iM ≫ gamma.hom = iM)
    (hcomm : Commute ((Aut.toEnd G) gamma) phi)
    (w : base k ⟶ M.X) (hw : pointEnd k phi (points k G M iM w) = points k G M iM w) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k (phi^m) h = (points k G M iM w)⁻¹^m ∧
      pointAut k gamma h = h ∧
      ((innerHom k G h).conj (innerEnd k G (points k G M iM w)⁻¹ * phi))^m = phi^m ∧
      Commute ((innerHom k G h).conj (innerEnd k G (points k G M iM w)⁻¹ * phi))
        ((Aut.toEnd G) gamma) :=
  exists_corrected_root k G M iM phi m FM hFM gamma hgamma hcomm
    (hLang K k M FM hDomain) w hw

end Feit.E6O7GammaFixedLangRootR44
