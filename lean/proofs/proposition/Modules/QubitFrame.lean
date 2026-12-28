import QubitTriangle

/-
The trace test charges the two poles and the three base points separately. Choose two orthogonal coordinates to retain both the mean and the cross moments under arbitrary tilt.
-/

namespace Geometry
open Real

theorem plane_support {B H R D k l : ℝ}
    (test : ∀ S T : ℝ, S^2+T^2 = 1 → k*S*H + l*T*R + l*D ≤ B) :
    √((k*H)^2+(l*R)^2) + l*D ≤ B := by
  let N := √((k*H)^2+(l*R)^2)
  have hN : N^2 = (k*H)^2+(l*R)^2 := Real.sq_sqrt (by positivity)
  by_cases hn : N = 0
  · change N + _ ≤ _
    have h₀ := test 1 0 (by norm_num)
    have h₁ := test (-1) 0 (by norm_num)
    linarith
  have eq : (k*H/N)^2 + (l*R/N)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hN, div_self (by positivity)]
  have h := test _ _ eq
  have z : k*(k*H/N)*H + l*(l*R/N)*R = N := by
    field_simp
    linarith
  rw [z] at h
  exact h

end Geometry

namespace Geometry
open Finset LinearMap
open scoped RealInnerProductSpace
noncomputable section

lemma two_axes (x y : V3) : ∃ z : V3, ‖z‖=1 ∧ ⟪x,z⟫=0 ∧ ⟪y,z⟫=0 := by
  let T := (innerₗ V3 x).prod (innerₗ V3 y)
  have hh : ¬ Function.Injective T := by
    intro hi
    have h := T.finrank_le_finrank_of_injective hi
    simp [V3,Module.finrank_prod] at h
  obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp hh)
  have h : (⟪x,v⟫,⟪y,v⟫) = ((0:ℝ),0) := hv
  refine ⟨‖v‖⁻¹ • v,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn)),
       inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [real_inner_smul_right,show ⟪x,v⟫=0 from congrArg Prod.fst h,mul_zero]
  rw [real_inner_smul_right,show ⟪y,v⟫=0 from congrArg Prod.snd h,mul_zero]

lemma bessel2 {x y : V3} (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ⟪x,y⟫=0) (u : V3) :
    ⟪x,u⟫^2+⟪y,u⟫^2 ≤ ‖u‖^2 := by
  have h := sq_nonneg ‖u-(⟪x,u⟫ • x+⟪y,u⟫ • y)‖
  rw [norm_sub_sq_real,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm x u,real_inner_comm y u,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,he,norm_smul,norm_smul,hx,hy,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at h
  linarith only [h]

lemma signed_cost {X Y q k l S T : ℝ}
    (h : X^2+Y^2 ≤ q^2) (hq : 0 ≤ q) (hk : k^2+l^2=1) (hs : S^2+T^2=1) :
    l^2*((T*X)^2+Y^2) ≤ (q+k*S*X)^2 ∧ 0 ≤ q+k*S*X := by
  constructor
  · have e : (q+k*S*X)^2 - l^2*((T*X)^2+Y^2) =
        (k*q+S*X)^2 + l^2*(q^2-X^2-Y^2) := by
      linear_combination (S^2*X^2-q^2)*hk - l^2*X^2*hs
    rw [← sub_nonneg,e]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
  have hb : (k*S*X)^2 ≤ q^2 := by
    rw [mul_pow,mul_pow]
    have hm : k^2*S^2 ≤ 1 := by nlinarith [sq_nonneg l,sq_nonneg T,sq_nonneg k]
    nlinarith [sq_nonneg Y]
  nlinarith

namespace Pair
variable {P : Parent} (B : Pair P)

def testMap (v w : V3) := (innerₗ V3 (B.R.M v)).smulRight w

lemma test_act (v w : V3) (i : Five) :
    B.testMap v w (P.v i - B.R.p) = ⟪v,B.U i⟫ • w := by
  rw [testMap,smulRight_apply,innerₗ_apply_apply,B.R.symm]
  rfl

lemma test_trace (v w : V3) :
    trace ℝ V3 (B.testMap v w) = ⟪B.R.M v,w⟫ := by
  rw [testMap,trace_smulRight,innerₗ_apply_apply]

lemma trace_limit : r0*(1+2*B.R.d) ≤ 1 := by
  rw [← B.R.tr,← B.R.sum_q P]
  refine (B.K.norm_test B.R.p B.radial B.R.M).trans ?_
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (B.radius i) (P.pos i))

end Pair
end
end Geometry

namespace Geometry.Pair
open Finset LinearMap Real
open scoped RealInnerProductSpace
noncomputable section
variable {P : Parent} (B : Pair P)

structure Frame where
  f : V3
  fe : ⟪f,B.e⟫=1
  zero : ∀ i ∈ B.base, ⟪f,B.U i⟫=0
  u : V3
  u1 : ‖u‖=1
  y : V3
  y1 : ‖y‖=1
  ye : ⟪y,B.e⟫=0
  yu : ⟪u,y⟫=0
  yp : ⟪B.R.p,y⟫=0
  v : V3
  v1 : ‖v‖=1
  vy : ⟪v,y⟫=0

namespace Frame
variable {B} (J : Frame B)
def g := J.u - ⟪J.u,B.e⟫ • J.f
lemma ge : ⟪J.g,B.e⟫=0 := by rw [g,inner_sub_left,real_inner_smul_left,J.fe]; ring

lemma gf : 0 < ‖B.R.M J.f‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := J.fe
  rw [B.R.inject (hz.trans (map_zero _).symm),inner_zero_left] at h
  norm_num at h

def apex := ‖B.R.M J.f‖⁻¹ • B.R.M J.f
lemma apex_unit : ‖J.apex‖=1 := by
  rw [apex,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr J.gf),inv_mul_cancel₀ J.gf.ne']

def test (l T : ℝ) := B.testMap J.f J.apex + l • (T • B.testMap J.g J.v + B.testMap J.y J.y)

lemma trace (l T : ℝ) : LinearMap.trace ℝ V3 (J.test l T) =
    ‖B.R.M J.f‖ + l*(T*⟪B.R.M J.g,J.v⟫+B.R.d) := by
  have h : ⟪B.R.M J.f,J.apex⟫=‖B.R.M J.f‖ := by
    rw [apex,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [J.gf.ne']
  have h' : ⟪B.R.M J.y,J.y⟫=B.R.d := by
    rw [B.R.M_apply]
    simp [real_inner_smul_left,J.yp,J.y1]
  rw [test,map_add,map_smul,map_add,map_smul,B.test_trace,B.test_trace,B.test_trace,h,h']
  rfl

lemma local_norm {k l S T : ℝ} (hk : k^2+l^2=1) (hs : S^2+T^2=1) (i : Five) :
    ‖J.test l T (P.v i-B.R.p)‖ ≤ B.q i+k*S*⟪J.g,B.U i⟫ := by
  simp only [test,LinearMap.add_apply,LinearMap.smul_apply,B.test_act]
  by_cases hi : i ∈ B.K.plus
  · obtain ⟨a,ha⟩ := B.axis i hi
    have h : B.U i = a • B.e := ha
    have hh := B.radius i
    rw [h,norm_smul,B.unit,mul_one] at hh
    simpa [h,real_inner_smul_right,J.ge,J.ye,J.fe,norm_smul,J.apex_unit] using hh
  have h0 := J.zero i (mem_compl.mpr hi)
  have hg : ⟪J.g,B.U i⟫=⟪J.u,B.U i⟫ := by
    rw [g,inner_sub_left,real_inner_smul_left,h0,mul_zero,sub_zero]
  rw [h0,zero_smul,zero_add,hg]
  have h := (bessel2 J.u1 J.y1 J.yu (B.U i)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (B.radius i) 2)
  obtain ⟨h1,h2⟩ := signed_cost h (B.R.q_pos (P.ball i)).le hk hs
  apply (sq_le_sq₀ (norm_nonneg _) h2).mp
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,smul_smul,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,J.vy,norm_smul,norm_smul,J.v1,J.y1,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  simpa using h1

lemma price {k l : ℝ} (hk : k^2+l^2 = 1) :
    √((k*⟪J.g,B.R.p⟫)^2+(l*(r0*⟪B.R.M J.g,J.v⟫))^2) + l*(r0*B.R.d) ≤
      1-r0*‖B.R.M J.f‖ := by
  apply plane_support
  intro S T hs
  have h := B.K.norm_test B.R.p B.radial (J.test l T)
  rw [J.trace] at h
  have hm : (∑ i, P.w i*⟪J.g,B.U i⟫) = -⟪J.g,B.R.p⟫ := by
    have e := congrArg (fun v => ⟪J.g,v⟫) (B.R.sum_U P)
    simp only [inner_sum,real_inner_smul_right,inner_neg_right] at e
    exact e
  have hq : (∑ i, P.w i*B.q i) = 1 := B.R.sum_q P
  have he := h.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (J.local_norm hk hs i) (P.pos i))
  simp only [mul_add,sum_add_distrib,hq] at he
  simp_rw [mul_left_comm (P.w _) (k*S)] at he
  rw [← mul_sum,hm] at he
  linarith only [he]
end Frame
end
end Geometry.Pair

namespace Geometry.Pair
open scoped RealInnerProductSpace
noncomputable section
variable {P : Parent} (B : Pair P)

def h : V3 := B.R.p - B.A • B.e
def Q (f : V3) : V3 := B.R.p - ⟪B.R.p,f⟫ • B.e

lemma orient (P : Parent) : ∃ B : Pair P, 0 ≤ B.A := by
  obtain ⟨B⟩ := pair_exists P
  rcases le_total 0 B.A with h | h
  · exact ⟨B,h⟩
  refine ⟨B.swap,?_⟩
  change 0 ≤ ⟪B.R.p,-B.e⟫
  rw [inner_neg_right]
  exact neg_nonneg.mpr h

lemma perpendicular : ⟪B.e,B.h⟫=0 := by
  rw [h,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,B.unit,
    real_inner_comm B.R.p B.e]
  unfold A
  ring

lemma length : ‖B.h‖^2+B.A^2+B.R.d^2=1 := by
  rw [h,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,B.unit]
  unfold A
  linarith only [B.R.unit]

lemma hp : ⟪B.R.p,B.h⟫=‖B.h‖^2 := by
  have he : B.R.p=B.h+B.A • B.e := by rw [h,sub_add_cancel]
  calc
    ⟪B.R.p,B.h⟫ = ⟪B.h+B.A • B.e,B.h⟫ := by rw [← he]
    _ = _ := by rw [inner_add_left,real_inner_smul_left,B.perpendicular,
      real_inner_self_eq_norm_sq]; ring

lemma normal_length {f : V3} (he : ⟪f,B.e⟫=1) : 1 ≤ ‖f‖ := by
  have h := real_inner_le_norm f B.e
  rwa [he,B.unit,mul_one] at h

lemma nonaxial {f : V3} (ho : 0 ≤ B.A) (he : ⟪f,B.e⟫=1)
    (hn : ∀ i ∈ B.base, ⟪f,B.U i⟫=0) : 0 < ‖B.h‖ := by
  by_contra! h
  have hz := norm_le_zero_iff.mp h
  have heq := sub_eq_zero.mp (show B.R.p - B.A • B.e = 0 from hz)
  have hu := B.length
  rw [hz,norm_zero] at hu
  have h1 : ⟪B.R.p,f⟫=B.A := by
    calc
      ⟪B.R.p,f⟫ = ⟪B.A • B.e,f⟫ := by rw [← heq]
      _ = _ := by rw [real_inner_smul_left,real_inner_comm f B.e,he,mul_one]
  have h2 := B.side he hn
  rw [h1] at h2
  have hp := B.b_pos
  have hl := B.normal_length he
  have hh := mul_le_mul_of_nonneg_left hl B.R.hd.le
  have hj : 4/5*B.R.d ≤ B.b := by
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold b at *
    nlinarith only [h2,hu,mul_le_mul_of_nonneg_left hh hp.le]
  have ht := B.trace_limit
  unfold r0 at ht
  unfold b at hj hp
  have ha : B.A ≤ 9/41 := by
    have h3 := pow_le_pow_left₀ (by linarith [B.R.hd]) hj 2
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [h3,hu]
  nlinarith [B.R.hd]

lemma Q_sq (f : V3) : ‖B.Q f‖^2=‖B.h‖^2+(B.A-⟪B.R.p,f⟫)^2 := by
  rw [Q,h,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,B.unit]
  unfold A
  ring

lemma Q_le {f : V3} (he : ⟪f,B.e⟫=1) : ‖B.Q f‖^2 ≤ ‖B.h‖^2 * ‖f‖^2 := by
  have h0 : ⟪B.h,f-B.e⟫=⟪B.R.p,f⟫-B.A := by
    rw [inner_sub_right,real_inner_comm B.e B.h,B.perpendicular,sub_zero,h,
      inner_sub_left,real_inner_smul_left,real_inner_comm f B.e,he,mul_one]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm B.h (f-B.e)) 2
  rw [sq_abs,h0,mul_pow,norm_sub_sq_real,he,B.unit] at h1
  rw [Q_sq]
  linarith only [h1]

end
end Geometry.Pair

namespace Geometry.Pair
open Real
open scoped RealInnerProductSpace
noncomputable section
variable {P : Parent} (B : Pair P)

theorem frame_data {f : V3} (he : ⟪f,B.e⟫=1)
    (hn : ∀ i ∈ B.base, ⟪f,B.U i⟫=0) (hh : 0 < ‖B.h‖)
    {D : ℝ} (hd : 0 < D) (hD : D^2=B.R.d^2+‖B.h‖^2) :
    ∃ J : Frame B, J.f=f ∧ ⟪J.g,B.R.p⟫ = ‖B.Q f‖ ∧
      ⟪B.R.M J.g,J.v⟫ = D*‖B.Q f‖/‖B.h‖ := by
  obtain ⟨y,hy,hye,hyp⟩ := two_axes B.e B.R.p
  have hyh : ⟪B.h,y⟫=0 := by
    rw [h,inner_sub_left,real_inner_smul_left,hye,hyp];ring
  have hyQ : ⟪B.Q f,y⟫=0 := by
    rw [Q,inner_sub_left,real_inner_smul_left,hye,hyp];ring
  have hq : 0 < ‖B.Q f‖ := by
    nlinarith [B.Q_sq f,norm_nonneg (B.Q f),sq_nonneg (B.A-⟪B.R.p,f⟫)]
  let u := ‖B.Q f‖⁻¹ • B.Q f
  let v := (D*‖B.h‖)⁻¹ • B.R.M B.h
  have hu : ‖u‖=1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),inv_mul_cancel₀ hq.ne']
  have huv : ⟪u,y⟫=0 := by unfold u; rw [real_inner_smul_left,hyQ,mul_zero]
  have hv : ‖v‖=1 := by
    have hm : ‖B.R.M B.h‖ = D*‖B.h‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_pos hd hh).le).mp
      rw [B.R.normM,B.hp,mul_pow,hD]
      ring
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos hd hh)),hm,
      inv_mul_cancel₀ (mul_pos hd hh).ne']
  have hvy : ⟪v,y⟫=0 := by
    unfold v
    rw [real_inner_smul_left,B.R.M_apply,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,hyp,hyh]
    ring
  let J : Frame B := ⟨f,he,hn,u,hu,y,hy,(real_inner_comm _ _).trans hye,huv,hyp,v,hv,hvy⟩
  have hp : ⟪J.g,B.R.p⟫ = ‖B.Q f‖ := by
    change ⟪u - ⟪u,B.e⟫ • f,B.R.p⟫ = _
    rw [inner_sub_left,real_inner_smul_left f B.R.p,real_inner_comm B.R.p f,mul_comm,
       ← real_inner_smul_right,← inner_sub_right]
    change ⟪u,B.Q f⟫=_
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,inv_mul_eq_div]
    field_simp
  refine ⟨J,rfl,hp,?_⟩
  have hg : ⟪J.g,B.h⟫=‖B.Q f‖ := by
    rw [h,inner_sub_right,real_inner_smul_right,J.ge,hp,mul_zero,sub_zero]
  change ⟪B.R.M J.g,v⟫ = _
  unfold v
  rw [real_inner_smul_right,B.R.symm,B.R.M2,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,B.hp,hg,hp]
  field_simp
  linarith only [hD]

end
end Geometry.Pair
