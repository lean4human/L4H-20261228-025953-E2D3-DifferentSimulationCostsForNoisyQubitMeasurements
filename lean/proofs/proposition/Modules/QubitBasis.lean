import Target
import Mathlib

/-
Real coordinates for Hermitian effects, including zero effects. We take the rational visibility 1857/5000.
-/

open Real
namespace Geometry

noncomputable def r0 : ℝ := 1857/5000

theorem threshold :
    r0 < 34/100 + 144/1000 * (12/55) ∧
    34/100 + 144/1000 * (12/55) < (13/35 : ℝ) ∧
    (4/29 : ℝ) < r0^2 ∧ r0 ≤ 1/2 := by
  norm_num [r0]

end Geometry


open Matrix
open scoped ComplexOrder
namespace Geometry
noncomputable section

def bloch (t x y z : ℝ) : QubitEffect :=
  !![(t:ℂ)+x, (y:ℂ)+z*Complex.I; (y:ℂ)-z*Complex.I, (t:ℂ)-x]

lemma bloch_add (a b c d e f g h : ℝ) :
    bloch a b c d + bloch e f g h = bloch (a+e) (b+f) (c+g) (d+h) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [bloch] <;> ring

lemma bloch_smul (r a b c d : ℝ) :
    r • bloch a b c d = bloch (r*a) (r*b) (r*c) (r*d) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [bloch] <;> ring

lemma bloch_one : bloch 1 0 0 0 = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [bloch]

lemma bloch_zero : bloch 0 0 0 0 = 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [bloch]

lemma bloch_inj {a b c d e f g h : ℝ} (he : bloch a b c d = bloch e f g h) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have h1 := congrArg Complex.re (congrFun (congrFun he 0) 0)
  have h2 := congrArg Complex.re (congrFun (congrFun he 1) 1)
  have h3 := congrArg Complex.re (congrFun (congrFun he 0) 1)
  have h4 := congrArg Complex.im (congrFun (congrFun he 0) 1)
  simp [bloch] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith,h3,h4⟩

lemma bloch_hermitian (t x y z : ℝ) : (bloch t x y z).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [bloch,sub_eq_add_neg]

lemma bloch_square (t x y z : ℝ) :
    bloch t x y z * bloch t x y z =
    bloch (t^2+x^2+y^2+z^2) (2*t*x) (2*t*y) (2*t*z) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [bloch, Matrix.mul_apply,Fin.sum_univ_two,pow_two] <;> ring

lemma direction_pos {x y z : ℝ} (h : x^2+y^2+z^2 = 1) : (bloch 1 x y z).PosSemidef := by
  have hh := Matrix.posSemidef_conjTranspose_mul_self (bloch 1 x y z)
  rw [(bloch_hermitian 1 x y z).eq,bloch_square] at hh
  have h0 := hh.smul (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [bloch_smul] at h0
  convert h0 using 1
  congr 1 <;> linarith

lemma bloch_trace (t x y z : ℝ) : (bloch t x y z).trace = (2:ℂ)*t := by
  simp [bloch, Matrix.trace,Fin.sum_univ_two]
  ring

lemma as_bloch {M : QubitEffect} (h : M.IsHermitian) :
    ∃ t x y z : ℝ, M = bloch t x y z := by
  refine ⟨((M 0 0).re+(M 1 1).re)/2,((M 0 0).re-(M 1 1).re)/2,(M 0 1).re,(M 0 1).im,?_⟩
  have d0 := congrArg Complex.im (h.apply 0 0)
  have d1 := congrArg Complex.im (h.apply 1 1)
  have hr := congrArg Complex.re (h.apply 0 1)
  have hi := congrArg Complex.im (h.apply 0 1)
  simp at d0 d1 hr hi
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [bloch] <;> linarith

lemma as_effect {M : QubitEffect} (h : M.PosSemidef) :
    ∃ t x y z : ℝ, M = bloch t x y z ∧ 0 ≤ t ∧ x^2+y^2+z^2 ≤ t^2 := by
  obtain ⟨t,x,y,z,rfl⟩ := as_bloch h.isHermitian
  refine ⟨t,x,y,z,rfl,?_,?_⟩
  · have h0 := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=0))).1
    have h1 := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=1))).1
    simp [bloch] at h0 h1
    linarith
  · have hd := (Complex.nonneg_iff.mp h.det_nonneg).1
    simp [Matrix.det_fin_two,bloch] at hd
    nlinarith

lemma noisy_bloch (r t x y z : ℝ) :
    noisyQubitEffect r (bloch t x y z) = bloch t (r*x) (r*y) (r*z) := by
  unfold noisyQubitEffect
  rw [bloch_trace,← bloch_one,bloch_smul,bloch_smul,bloch_add]
  simp
  congr 1
  ring

end
end Geometry

namespace Geometry
open Matrix
open scoped ComplexOrder RealInnerProductSpace
noncomputable section

abbrev V3 := EuclideanSpace ℝ (Fin 3)
abbrev Five := Fin 5
abbrev Coeff := Five → ℝ
abbrev Space := ℝ × V3

lemma norm3 (v : V3) : ‖v‖^2 = (v 0)^2+(v 1)^2+(v 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]


def encode : Space →ₗ[ℝ] QubitEffect where
  toFun v := bloch v.1 (v.2 0) (v.2 1) (v.2 2)
  map_add' p q := by simp [bloch_add]
  map_smul' t p := by simp [bloch_smul]

lemma encode_apply (t : ℝ) (v : V3) :
    encode (t,v) = bloch t (v 0) (v 1) (v 2) := rfl

lemma encode_inj : Function.Injective encode := by
  rintro ⟨t,v⟩ ⟨s,w⟩ he
  obtain ⟨h,h0,h1,h2⟩ := bloch_inj he
  refine Prod.ext h ?_
  change v = w
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma encode_one : encode (1,0) = 1 := bloch_one

lemma encode_noise (r : ℝ) (v : Space) :
    noisyQubitEffect r (encode v) = encode (v.1,r • v.2) := by
  rcases v with ⟨t,w⟩
  rw [encode_apply,noisy_bloch]
  rfl

lemma encode_ray (v : V3) : (encode (‖v‖,v)).PosSemidef := by
  by_cases hv : v = 0
  · subst v
    rw [norm_zero, show ((0:ℝ),(0:V3)) = (0:Space) by rfl, map_zero]
    exact Matrix.PosSemidef.zero
  have hn := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have h : (encode (1,u)).PosSemidef := by
    rw [encode_apply]
    apply direction_pos
    rw [← norm3,hu,one_pow]
  have hh := h.smul hn.le
  rw [← map_smul] at hh
  convert hh using 2
  exact Prod.ext (by simp) (by simp [u,smul_smul,hn.ne'])

lemma exists_encoding {M : QubitEffect} (h : M.PosSemidef) :
    ∃ (t : ℝ) (v : V3), 0 ≤ t ∧ ‖v‖ ≤ 1 ∧ M = encode (t • ((1:ℝ),v)) := by
  obtain ⟨t,x,y,z,e,ht,hn⟩ := as_effect h
  let w : V3 := WithLp.toLp 2 ![x,y,z]
  have hw : ‖w‖ ≤ t := by
    apply (sq_le_sq₀ (norm_nonneg w) ht).mp
    rw [norm3]
    simpa [w] using hn
  have hM : M = encode (t,w) := by rw [e,encode_apply]; simp [w]
  by_cases he : t = 0
  · subst t
    have hh : w = 0 := norm_le_zero_iff.mp hw
    exact ⟨0,0,le_rfl,by simp, by rw [zero_smul,hM,hh]; rfl⟩
  have hp := lt_of_le_of_ne ht (Ne.symm he)
  refine ⟨t,t⁻¹ • w,ht,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hw
  rw [hM]
  congr 1
  exact Prod.ext (by simp) (by simp [smul_smul,he])

end
end Geometry
