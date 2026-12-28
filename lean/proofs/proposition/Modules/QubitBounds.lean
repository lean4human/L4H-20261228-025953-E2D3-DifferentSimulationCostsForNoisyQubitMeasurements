import QubitBasis

/-
Reduce the constraints to a scalar contradiction. The two ranges of x meet at 431/500. The polynomial identities exhibit positive terms on each interval, and all arithmetic is exact.
-/

open Real
namespace Geometry

/-- Normalized variables for any direction of tilt. Here u = 2z/x² − A. -/
structure Cone (x A u G F D : ℝ) : Prop where
  pos : 0 < x
  small : x < 1
  ori : 0 ≤ A
  len : D^2 = 1-A^2
  nonneg : 0 ≤ D
  gpos : 0 < G
  fpos : 0 < F
  geq : (1-x^2)*(G^2-1+x^2*A*u) = x^4/4*(A-u)^2
  feq : F^2 = x^2 + (G^2-1+x^2*A*u)
  eu : 4/5*G ≤ x*(1-|u|)

namespace Cone
variable {x A u G F D : ℝ} (c : Cone x A u G F D)
include c

theorem hx : 0 < 1-x^2 := by nlinarith [c.pos,c.small]

theorem g_lower : 1-u^2 ≤ G^2 := by
  apply (mul_le_mul_iff_right₀ c.hx).mp
  nlinarith only [c.geq, sq_nonneg (x^2/2*A-(1-x^2/2)*u)]

theorem g_upper : 16/25*G^2 ≤ x^2*(1-|u|)^2 := by
  have h := pow_le_pow_left₀ (by linarith [c.gpos]) c.eu 2
  nlinarith only [h]

theorem abs_lt : |u| < 1 := by
  have h := c.pos
  by_contra! h'
  nlinarith only [c.eu, c.gpos, mul_nonneg h.le (sub_nonneg.mpr h')]

theorem umax : (x^2+16/25)*|u| ≤ x^2-16/25 := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr c.abs_lt)).mp
  nlinarith only [c.g_upper, c.g_lower, sq_abs u]

theorem xlo : 4/5 ≤ x := by
  have e : 0 ≤ (x^2+16/25)*|u| := by positivity
  nlinarith only [e, c.umax, c.pos]

theorem u_small : |u| ≤ 9/41 := by
  have p := mul_nonneg c.hx.le (sub_nonneg.mpr c.abs_lt.le)
  nlinarith only [p, c.umax]

theorem angle : A ≤ 9/16 := by
  have ht := c.hx
  have hp := c.pos
  have ha := c.ori
  have h : (1-x^2)*x^2*(1-|u|)*(1+A) ≤ (1-x^2)*G^2 := by
    nlinarith only [c.geq, sq_nonneg ((1-x^2) - x^2/2*(A-u)),
      mul_nonneg (by positivity : 0 ≤ (1-x^2)*x^2*(1+A)) (sub_nonneg.mpr (le_abs_self u))]
  have b : 1+A ≤ 25/16*(1-|u|) := by
    apply (mul_le_mul_iff_right₀ (show 0 < (1-x^2)*x^2*(1-|u|) from
      mul_pos (mul_pos ht (sq_pos_of_pos hp)) (sub_pos.mpr c.abs_lt))).mp
    nlinarith only [h, mul_le_mul_of_nonneg_left c.g_upper ht.le]
  linarith [abs_nonneg u]

theorem normD : 1-11/20*A^2 ≤ D := by
  have h : 9/11 ≤ D := by nlinarith [c.angle,c.len,c.ori,c.nonneg]
  nlinarith only [c.len,
    mul_nonneg (show 0 ≤ 1-D by nlinarith [c.len,sq_nonneg A]) (sub_nonneg.mpr h)]

theorem f_bounds : x ≤ F ∧ F^2 ≤ (41/16)*x^2-1 := by
  have e : 0 ≤ G^2-1+x^2*A*u := by
    apply nonneg_of_mul_nonneg_right _ c.hx
    rw [c.geq]
    positivity
  constructor
  · nlinarith only [e,c.feq,c.fpos,c.pos]
  have h : A*u ≤ |u| := by
    nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self u) c.ori,
      mul_le_mul_of_nonneg_right c.angle (abs_nonneg u), abs_nonneg u]
  have k : A*u ≤ (25/16)*(2*|u|-|u|^2) := by
    nlinarith only [h, abs_nonneg u, mul_le_mul_of_nonneg_right c.abs_lt.le (abs_nonneg u)]
  nlinarith only [c.feq,c.g_upper,mul_le_mul_of_nonneg_left k (sq_nonneg x)]

end Cone
end Geometry

open Real
namespace Geometry

def Budget (x G F D : ℝ) : Prop :=
  ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    √(((1-x^2) - ((1-x^2)-r0^2)*l^2)*G^2) + l*(r0*x*D) ≤ 1-r0*F

theorem budget_test {a b G q B N : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (hn : 0 < N)
    (hs : b*N^2 = b*a*G^2 + a*q^2)
    (hp : (a-b)*q^2 ≤ b^2*G^2)
    (h : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → √((a-b*l^2)*G^2) + l*q ≤ B) : N ≤ B := by
  let l := a*q/(b*N)
  have h0 : 0 ≤ l := by unfold l; positivity
  have h1 : l ≤ 1 := by
    unfold l
    rw [div_le_iff₀ (by positivity),one_mul]
    have hk : (a*q)^2 ≤ (b*N)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hp ha.le,
        congrArg (fun y => b*y) hs]
    nlinarith [mul_pos hb hn, mul_nonneg ha.le hq]
  have he : N - l*q = a*G^2/N := by
    unfold l
    field_simp
    nlinarith only [hs]
  have he' : (a*G^2/N)^2 = (a-b*l^2)*G^2 := by
    unfold l
    field_simp
    nlinarith only [congrArg (fun y => G^2*y) hs]
  have hv := h l h0 h1
  rw [← he',Real.sqrt_sq (by positivity),← he] at hv
  linarith

namespace Cone
variable {x A u G F D : ℝ} (c : Cone x A u G F D)
include c

theorem budget_low (hl : x ≤ 431/500) (h : Budget x G F D) :
    (1-x^2-r0^2)*(1-x^2)*G^2+(1-x^2)*(r0*x*D)^2 ≤ (1-x^2-r0^2)*(1-r0*F)^2 := by
  have ha := c.hx
  have hx := c.pos
  have hg := c.gpos
  have hd := c.nonneg
  have hr : 0 < r0 := by norm_num [r0]
  have hb : 0 < 1-x^2-r0^2 := by unfold r0; nlinarith
  have hz : D ≤ G := by
    have hv : (1-x^2)*D^2 ≤ (1-x^2)*G^2 := by
      nlinarith only [c.geq,congrArg (fun y => (1-x^2)*y) c.len,
        sq_nonneg ((1-x^2/2)*A-x^2/2*u)]
    nlinarith only [(mul_le_mul_iff_right₀ ha).mp hv,hg,hd]
  have hq : r0^2*x*D ≤ (1-x^2-r0^2)*G := by
    have hp : r0^2*x ≤ 1-x^2-r0^2 := by unfold r0; nlinarith
    exact mul_le_mul hp hz hd hb.le
  let N := √((1-x^2)*G^2+(1-x^2)*(r0*x*D)^2/(1-x^2-r0^2))
  have hn : 0 < N := by unfold N; positivity
  have he : (1-x^2-r0^2)*N^2 = (1-x^2-r0^2)*(1-x^2)*G^2+(1-x^2)*(r0*x*D)^2 := by
    unfold N
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hv : N ≤ 1-r0*F := by
    apply budget_test ha hb (by positivity) hn he _ h
    nlinarith only [pow_le_pow_left₀ (by positivity) hq 2]
  rw [← he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hv 2) hb.le

theorem budget_high (h : Budget x G F D) : G+F+x*D ≤ 2693/1000 := by
  have hh := h 1 (by norm_num) le_rfl
  have hr : 0 < r0 := by norm_num [r0]
  have hg := c.gpos
  rw [show ((1-x^2)-((1-x^2)-r0^2)*1^2)*G^2=(r0*G)^2 by ring,
    Real.sqrt_sq (by positivity)] at hh
  unfold r0 at hh
  linarith

end Cone
end Geometry

namespace Geometry
noncomputable section

def h2 (x : ℝ) := 1-x^2
def gap (x : ℝ) := h2 x-r0^2
def denom (x : ℝ) := 17/5*x-279/250
def lowM (x : ℝ) := 4*h2 x*denom x
def lowV (x : ℝ) := gap x*(gap x*denom x+2*r0)*x^4
def lowJ (x : ℝ) := gap x*x^2*h2 x
def lowP (x : ℝ) := h2 x*r0^2*x^2
def lowB (x : ℝ) := gap x*(h2 x-(1-r0*x)^2)+lowP x
def chord (x : ℝ) := 2/3-2/9*x
def highM (x : ℝ) := 4*h2 x
def highV (x : ℝ) := (2*chord x+17/100)*x^4
def highJ (x : ℝ) := (chord x+17/100)*x^2
def highP (x : ℝ) := 11/20*x
def highB (x : ℝ) := 2*x-1693/1000
def leading (M V P : ℝ) := V-P*M
def loss (M V P J C : ℝ) := (P+J)*V+J^2*M/4+C*leading M V P
def testPoly (x M V P J B C : ℝ) :=
  leading M V P*B*(x^2+16/25)^2-loss M V P J C*(x^2-16/25)^2

theorem alpha_pos {x : ℝ} (hl : 4/5 ≤ x) (hu : x ≤ 431/500) :
    0 < leading (lowM x) (lowV x) (lowP x) := by
  rcases le_total x (1683/2000) with h | h
  · let t := 1683/2000-x
    have ht : 0 ≤ t := by unfold t; linarith
    have hq : 0 ≤ (83/2000)-t := by unfold t; linarith
    have he : leading (lowM x) (lowV x) (lowP x) =
          (31980535299694037602152575247411/1600000000000000000000000000000000) +
            (24646593323728854427589937279/160000000000000000000000000000)*t +
            (9260874227847865917893427/4000000000000000000000000)*t^1*((83/2000)-t) +
            (15441794826931315009917/10000000000000000000000)*t^3 +
            (65831130036759299167/3125000000000000000)*t^4 +
            (1946479691153185411/25000000000000000)*t^4*((83/2000)-t) +
            (3165930227839/31250000000)*t^6 +
            (8927909159/125000000)*t^6*((83/2000)-t) +
            (15308/625)*t^8 +
            (17/5)*t^8*((83/2000)-t) := by
      unfold lowM lowV lowP gap denom h2 r0 leading t
      ring
    rw [he]
    positivity
  · let t := x-1683/2000
    have ht : 0 ≤ t := by unfold t; linarith
    have hq : 0 ≤ (41/2000)-t := by unfold t; linarith
    have he : leading (lowM x) (lowV x) (lowP x) =
          (5549617483016607187150912506819/400000000000000000000000000000000) +
            (47717392037207848066092318147/160000000000000000000000000000)*((41/2000)-t) +
            (11734371181785878376218433/5000000000000000000000000)*t^1*((41/2000)-t) +
            (15441794826931315009917/10000000000000000000000)*t^2*((41/2000)-t) +
            (242971178990772635157/10000000000000000000)*t^4 +
            (1946479691153185411/25000000000000000)*t^5 +
            (26068458282909/250000000000)*t^6 +
            (8927909159/125000000)*t^7 +
            (246339/10000)*t^8 +
            (17/5)*t^9 := by
      unfold lowM lowV lowP gap denom h2 r0 leading t
      ring
    rw [he]
    positivity

theorem low_pos {x : ℝ} (hl : 4/5 ≤ x) (hu : x ≤ 431/500) :
    0 < testPoly x (lowM x) (lowV x) (lowP x) (lowJ x) (lowB x) 0 := by
  rcases le_total x (1683/2000) with h | h
  · let t := 1683/2000-x
    have ht : 0 ≤ t := by unfold t; linarith
    have hq : 0 ≤ (83/2000)-t := by unfold t; linarith
    have he : testPoly x (lowM x) (lowV x) (lowP x) (lowJ x) (lowB x) 0 =
          (46887107980876973084452828411051337818959581481408191506208859/64000000000000000000000000000000000000000000000000000000000000000000) +
            (1661177124036605083883165923733542126457203617867145319217/32000000000000000000000000000000000000000000000000000000000000000)*t +
            (152084299845044727205966407600363944656219131734826473122329/3200000000000000000000000000000000000000000000000000000000000)*t^2 +
            (9760257895135527147237919247845271660466822545063694357/800000000000000000000000000000000000000000000000000000000)*t^2*((83/2000)-t) +
            (8360066221377957298863415769183998686776771753290504101/800000000000000000000000000000000000000000000000000000)*t^3*((83/2000)-t) +
            (16543000975649751213898771827711755920416966318355979/400000000000000000000000000000000000000000000000000)*t^5 +
            (2707303775846512862711044643004110427971482739989/500000000000000000000000000000000000000000000000)*t^5*((83/2000)-t) +
            (54203627342481673602623080553006749275020716007/100000000000000000000000000000000000000000000)*t^6*((83/2000)-t) +
            (41332249209278636368089572894244607961831129/25000000000000000000000000000000000000000)*t^8 +
            (77598910386353653605234502739281651980553/25000000000000000000000000000000000000)*t^8*((83/2000)-t) +
            (4070504867694927948604819478447606101/1250000000000000000000000000000000)*t^10 +
            (72210239228170316430141763195250597/31250000000000000000000000000000)*t^10*((83/2000)-t) +
            (601562119232658457894822873751/625000000000000000000000000)*t^12 +
            (31295167552674678392057893/156250000000000000000000)*t^12*((83/2000)-t) +
            (9802767100822250799/1250000000000000000)*t^13*((83/2000)-t) +
            (38555844366404783/3125000000000000)*t^15 +
            (5571/3125)*t^15*((83/2000)-t) := by
      unfold testPoly loss lowJ lowB lowM lowV lowP gap denom h2 r0 leading t
      ring
    rw [he]
    positivity
  · let t := x-1683/2000
    have ht : 0 ≤ t := by unfold t; linarith
    have hq : 0 ≤ (41/2000)-t := by unfold t; linarith
    have he : testPoly x (lowM x) (lowV x) (lowP x) (lowJ x) (lowB x) 0 =
          (23409499859395736138006809304089131295887418066537819274060481/32000000000000000000000000000000000000000000000000000000000000000000) +
            (1661177124036605083883165923733542126457203617867145319217/32000000000000000000000000000000000000000000000000000000000000000)*((41/2000)-t) +
            (138569890215670850782768408009525120787078964759487622108339/4000000000000000000000000000000000000000000000000000000000000)*t^2 +
            (5225437863792749278804045827790995502706518593867920573039/8000000000000000000000000000000000000000000000000000000000)*t^2*((41/2000)-t) +
            (22605036108198198429854969220220594686571055386621930667/2000000000000000000000000000000000000000000000000000000)*t^3*((41/2000)-t) +
            (83164417305039277204703892549297461933128097726618069/2000000000000000000000000000000000000000000000000000)*t^4*((41/2000)-t) +
            (17079897795436868819666489143489580093190631662927/1000000000000000000000000000000000000000000000000)*t^6 +
            (54203627342481673602623080553006749275020716007/100000000000000000000000000000000000000000000)*t^7 +
            (89105207980624625985413609515849593038048157/50000000000000000000000000000000000000000)*t^8 +
            (77598910386353653605234502739281651980553/25000000000000000000000000000000000000)*t^9 +
            (209518693240684533693942740267586104601/62500000000000000000000000000000000)*t^10 +
            (72210239228170316430141763195250597/31250000000000000000000000000000)*t^11 +
            (606757117046402454507904483989/625000000000000000000000000)*t^12 +
            (62436757390408063735725711/312500000000000000000000)*t^13 +
            (25304393302566925049/3125000000000000000)*t^13*((41/2000)-t) +
            (38901246366404783/3125000000000000)*t^14*((41/2000)-t) +
            (5571/3125)*t^15*((41/2000)-t) := by
      unfold testPoly loss lowJ lowB lowM lowV lowP gap denom h2 r0 leading t
      ring
    rw [he]
    positivity

theorem beta_pos {x : ℝ} (hl : 431/500 ≤ x) (hu : x ≤ 1) :
    0 < leading (highM x) (highV x) (highP x) := by
  let t := x-431/500
  have ht : 0 ≤ t := by unfold t; linarith
  have hq : 0 ≤ (69/500)-t := by unfold t; linarith
  have he : leading (highM x) (highV x) (highP x) =
        (36899844168961/281250000000000) +
          (74935310101/14062500000)*t +
          (214757387/22500000)*t^2 +
          (9035381/2250000)*t^3 +
          (2131/4500)*t^3*((69/500)-t) +
          (4/9)*t^4*((69/500)-t) := by
    unfold highM highV highP chord h2 leading t
    ring
  rw [he]
  positivity

theorem high_pos {x : ℝ} (hl : 431/500 ≤ x) (hu : x ≤ 1) :
    0 < testPoly x (highM x) (highV x) (highP x) (highJ x) (highB x) (7/100) := by
  let t := x-431/500
  have ht : 0 ≤ t := by unfold t; linarith
  have hq : 0 ≤ (69/500)-t := by unfold t; linarith
  have he : testPoly x (highM x) (highV x) (highP x) (highJ x) (highB x) (7/100) =
        (290728165347413412925999133309/366210937500000000000000000000000) +
          (3723717759049362504486337598707/6591796875000000000000000000000)*t +
          (773480362736556816847817141093/39550781250000000000000000000)*t^2 +
          (1188132966340098611406917197/15820312500000000000000000)*t^3 +
          (1062438415367506213657993/7910156250000000000000)*t^4 +
          (22153984340226299137153/158203125000000000000)*t^5 +
          (9387923010988508707/105468750000000000)*t^6 +
          (20729348685549133/632812500000000)*t^7 +
          (309397719161/63281250000)*t^8 +
          (238515557/337500000)*t^8*((69/500)-t) +
          (118414/253125)*t^9*((69/500)-t) +
          (413/2250)*t^10*((69/500)-t) +
          (4/81)*t^11*((69/500)-t) := by
    unfold testPoly loss highJ highB highM highV highP chord h2 leading t
    ring
  rw [he]
  positivity

end
end Geometry


namespace Geometry
theorem complete_square {A u M V P J C B : ℝ}
    (hm : 0 < M) (hl : 0 < leading M V P)
    (h : 0 < leading M V P * B - loss M V P J C * u^2) :
    0 < M*B + V*(A-u)^2 - M*(P*A^2 + J*A*u + C*u^2) := by
  apply pos_of_mul_pos_right _ hl.le
  unfold loss leading at *
  nlinarith only [mul_pos hm h, sq_nonneg ((V-P*M)*A-(V+J*M/2)*u)]

theorem test_low {x u M V P J C B : ℝ}
    (ht : 0 < testPoly x M V P J B C)
    (hloss : 0 ≤ loss M V P J C)
    (hu : (x^2+16/25)*|u| ≤ x^2-16/25) :
    0 < leading M V P * B - loss M V P J C * u^2 := by
  have h := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,sq_abs] at h
  apply pos_of_mul_pos_right _ (sq_nonneg (x^2+16/25))
  unfold testPoly at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_left h hloss]

noncomputable def tiltCost (x u : ℝ) := (25/16)*x^2*(1-|u|)^2-1

theorem chord_ineq {x u : ℝ}
    (hu : (x^2+16/25)*|u| ≤ x^2-16/25) :
    tiltCost x u * (x^2-16/25)^2 ≤
    (25/16*(x^2-16/25))*((x^2-16/25)^2-(x^2+16/25)^2*u^2) := by
  let T := x^2-16/25
  let N := x^2+16/25
  have ht : 0 ≤ T := le_trans (by positivity) hu
  have hn : 0 ≤ N := by unfold N; positivity
  have h' : x^2*(2-|u|) ≥ N := by unfold N; linarith [abs_nonneg u]
  have h'' : x^2*(2-|u|)*T ≥ N^2*|u| := by
    nlinarith only [mul_le_mul_of_nonneg_right h' ht, mul_le_mul_of_nonneg_left hu hn,
      show N*(x^2+16/25)*|u|=N^2*|u| by unfold N; ring,
      show N*(x^2-16/25) = N*T by rfl]
  have q := mul_le_mul_of_nonneg_left h'' (mul_nonneg (abs_nonneg u) ht)
  unfold T N at q
  unfold tiltCost
  rw [← sq_abs u]
  nlinarith only [q]

theorem test_high {x u M V P J C B s : ℝ}
    (ht : 0 < testPoly x M V P J B C)
    (hl : 0 < leading M V P)
    (hs : 0 ≤ s) (hb : s*(25/16*(x^2-16/25)) < B)
    (hx : 0 < x^2-16/25) (hu : (x^2+16/25)*|u| ≤ x^2-16/25) :
    0 < leading M V P * (B - s*tiltCost x u) - loss M V P J C * u^2 := by
  have h := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,sq_abs] at h
  have hh := mul_le_mul_of_nonneg_left (chord_ineq hu) (mul_nonneg hl.le hs)
  have h0 : 0 < leading M V P*(B-s*(25/16*(x^2-16/25))) := mul_pos hl (sub_pos.mpr hb)
  have hp : 0 < leading M V P*(B-s*(25/16*(x^2-16/25))) *
      ((x^2-16/25)^2-(x^2+16/25)^2*u^2) + testPoly x M V P J B C*u^2 := by
    by_cases hz : u = 0
    · rw [hz]
      norm_num
      exact mul_pos h0 (sq_pos_of_pos hx)
    exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (sub_nonneg.mpr h)) (mul_pos ht (sq_pos_of_ne_zero hz))
  apply pos_of_mul_pos_right _ (sq_nonneg (x^2-16/25))
  unfold testPoly at hp
  nlinarith only [hp, hh]

end Geometry

namespace Geometry.Cone

variable {x A u G F D : ℝ} (c : Cone x A u G F D)
include c

theorem f_line : F + x ≤ denom x := by
  have k : 0 < 12/5*x-279/250 := by linarith [c.xlo]
  have v : F^2 ≤ (12/5*x-279/250)^2 := by
    nlinarith only [c.f_bounds.2,sq_nonneg ((144/25-41/16)*x-(12/5)*(279/250))]
  unfold denom
  nlinarith

theorem low_contradiction (hl : x ≤ 431/500) (b : Budget x G F D) : False := by
  have hr : 0 < r0 := by norm_num [r0]
  have hd : 0 < denom x := by linarith [c.f_line,c.fpos,c.pos]
  have hg : 0 < gap x := by unfold gap h2 r0; nlinarith [c.pos]
  have ht : 0 < h2 x := c.hx
  have hx := c.pos
  have hm : 0 < lowM x := by unfold lowM; positivity
  have hL : 0 ≤ loss (lowM x) (lowV x) (lowP x) (lowJ x) 0 := by
    unfold loss
    rw [zero_mul, add_zero]
    unfold lowV lowP lowJ
    positivity
  have hq := complete_square (A := A) hm (alpha_pos c.xlo hl)
    (test_low (low_pos c.xlo hl) hL c.umax)
  have hq' : 0 < lowM x * lowB x + lowV x*(A-u)^2 -
      lowM x*(lowP x*A^2 + lowJ x*A*u) := by simpa using hq
  have hi := c.budget_low hl b
  change gap x * h2 x * G^2 + h2 x*(r0*x*D)^2 ≤ gap x * (1-r0*F)^2 at hi
  have htest : 0 < lowM x * (gap x*h2 x*G^2 + h2 x*(r0*x*D)^2 - gap x*(1-r0*F)^2) := by
    have hf : F^2-x^2 ≤ denom x*(F-x) := by
      nlinarith only [mul_le_mul_of_nonneg_right c.f_line (sub_nonneg.mpr c.f_bounds.1)]
    have he : 4*h2 x*(F^2-x^2) = x^4*(A-u)^2 := by
      unfold h2
      nlinarith only [c.geq,congrArg (fun y => (1-x^2)*y) c.feq]
    have he' : G^2-1 = F^2-x^2-x^2*A*u := by linarith [c.feq]
    unfold lowB lowM lowV lowJ lowP at hq'
    unfold lowM
    have hi' : gap x = h2 x-r0^2 := rfl
    rw [show G^2=F^2-x^2-x^2*A*u+1 by linarith, mul_pow (_*_) D, c.len]
    rw [show gap x*(gap x*denom x+2*r0)*x^4*(A-u)^2 =
         gap x*(gap x*denom x+2*r0)*(4*h2 x*(F^2-x^2)) by rw [he]; ring] at hq'
    rw [hi'] at hq' ⊢
    have hf' := mul_le_mul_of_nonneg_left hf
      (show 0 ≤ 8*h2 x*r0*(h2 x-r0^2) by rw [← hi']; positivity)
    nlinarith only [hq',hf']
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hi))) htest
end Geometry.Cone


namespace Geometry.Cone
variable {x A u G F D : ℝ} (c : Cone x A u G F D)
include c

theorem chord_cap : chord x * (1+5/4*x) ≤ 1 ∧ 4/9 ≤ chord x := by
  unfold chord
  constructor
  · nlinarith [c.small]
  · linarith [c.small]

theorem f_chord : chord x*(F^2-x^2) ≤ F-x := by
  have h : F ≤ 5/4*x := by nlinarith [c.f_bounds.2,c.hx,c.pos]
  have k : chord x*(F+x) ≤ 1 := by
    apply le_trans _ c.chord_cap.1
    exact mul_le_mul_of_nonneg_left (by linarith [c.small]) (by linarith [c.chord_cap.2])
  nlinarith only [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr c.f_bounds.1)]

theorem g_chord : chord x*(G^2-1) - (7/100)*u^2 ≤ G-1 := by
  by_cases h : 1 ≤ G
  · have v : G ≤ 5/4*x := by nlinarith [c.eu,c.pos,abs_nonneg u]
    have k : chord x*(G+1) ≤ 1 := by
      apply le_trans _ c.chord_cap.1
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [c.chord_cap.2])
    nlinarith only [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr h),sq_nonneg u]
  have v : 97/100 ≤ G := by
    have h' : u^2 ≤ (9/41:ℝ)^2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) c.u_small 2
    nlinarith [c.g_lower,c.gpos]
  have h' : 1 ≤ (chord x+7/100)*(G+1) := by nlinarith [c.chord_cap.2]
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-G), c.g_lower]

theorem high_contradiction (hl : 431/500 ≤ x) (b : Budget x G F D) : False := by
  have hm : 0 < highM x := by unfold highM h2; linarith [c.hx]
  have hb : 17/100*(25/16*(x^2-16/25)) < highB x := by
    unfold highB
    nlinarith [c.small]
  have hx : 0 < x^2-16/25 := by nlinarith
  have hq := complete_square (A := A) hm (beta_pos hl c.small.le)
    (test_high (high_pos hl c.small.le) (beta_pos hl c.small.le) (by norm_num) hb hx c.umax)
  have e : highM x * (G^2-1+x^2*A*u) = x^4*(A-u)^2 := by
    unfold highM h2
    nlinarith only [c.geq]
  unfold highB highV highP highJ at hq
  rw [mul_assoc (2*chord x+17/100) (x^4),← e] at hq
  have e' : G^2-1 ≤ tiltCost x u := by unfold tiltCost; nlinarith only [c.g_upper]
  have hv := c.budget_high b
  have d' := mul_le_mul_of_nonneg_left c.normD c.pos.le
  have f' := c.f_chord
  rw [c.feq] at f'
  have h : 0 < (2*x-1693/1000-17/100*tiltCost x u) +
      (2*chord x+17/100)*(G^2-1+x^2*A*u) -
      (11/20*x*A^2+(chord x+17/100)*x^2*A*u+7/100*u^2) := by
    apply pos_of_mul_pos_right _ hm.le
    linarith only [hq]
  linarith only [h,hv,d',f',c.g_chord,e']

theorem no_budget : ¬ Budget x G F D := by
  intro b
  rcases le_total x (431/500) with h | h
  · exact c.low_contradiction h b
  exact c.high_contradiction h b

end Geometry.Cone

namespace Geometry

theorem to_cone {x A u G F D z H q L : ℝ}
    (hx : 0 < x) (hx' : x < 1) (ha : 0 ≤ A) (ha' : A < 1)
    (hD : 0 < D) (hD' : D^2 = 1-A^2) (hH : H^2 = (1-x^2)*D^2)
    (hG : 0 < G) (hF : 0 < F)
    (hq : q^2 = H^2+(A-z)^2)
    (hq' : q^2 = (1-x^2)*G^2)
    (hf : F^2=x^2*G^2+z^2) (hu : 2*z=x^2*(A+u))
    (hL : G ≤ D*L)
    (hp : (4/5*(x*D)*L+2*z)*(1-A) ≤ (x*D)^2)
    (hm : (4/5*(x*D)*L-2*z)*(1+A) ≤ (x*D)^2) :
    Cone x A u G F D := by
  have hzz : (1-x^2)*(G^2-1) = z^2-x^2*A*u := by
    rw [hH,hD'] at hq
    nlinarith only [hq,hq',congrArg (fun y => y*A) hu]
  have hz' : 4*z^2=x^4*(A+u)^2 := by
    rw [show 4*z^2=(2*z)^2 by ring,hu]
    ring
  refine ⟨hx,hx',ha,hD',hD.le,hG,hF,?_,?_,?_⟩
  · nlinarith only [hzz,hz',congrArg (fun y => y*x^2*A) hu]
  · nlinarith only [hf,hzz]
  have hl : 4/5*x*G ≤ 4/5*(x*D)*L := by
    nlinarith only [mul_le_mul_of_nonneg_left hL hx.le]
  apply (mul_le_mul_iff_right₀ hx).mp
  rcases le_total 0 u with h | h
  · have h1 : 4/5*(x*D)*L+2*z ≤ x^2*(1+A) := by
      apply (mul_le_mul_iff_right₀ (sub_pos.mpr ha')).mp
      nlinarith only [hp,congrArg (fun y => x^2*y) hD']
    rw [abs_of_nonneg h]
    nlinarith only [h1,hl,hu]
  have h1 : 4/5*(x*D)*L-2*z ≤ x^2*(1-A) := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < 1+A)).mp
    nlinarith only [hm,congrArg (fun y => x^2*y) hD']
  rw [abs_of_nonpos h]
  nlinarith only [h1,hl,hu]

theorem to_budget {x G F D q f : ℝ}
    (hq : q^2 = (1-x^2)*G^2) (hf : F ≤ f)
    (cost : ∀ k l : ℝ, k^2+l^2=1 →
      Real.sqrt ((k*q)^2+(l*(r0*G))^2)+l*(r0*(x*D)) ≤ 1-r0*f) :
    Budget x G F D := by
  intro l hl hu
  let k := Real.sqrt (1-l^2)
  have hk : k^2 = 1-l^2 := Real.sq_sqrt (by nlinarith)
  have h := cost k l (by linarith)
  rw [show (k*q)^2+(l*(r0*G))^2 =
      ((1-x^2)-((1-x^2)-r0^2)*l^2)*G^2 by rw [mul_pow,hq,hk]; ring] at h
  rw [mul_assoc r0 x D]
  exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hf (by norm_num [r0])) _)

end Geometry
