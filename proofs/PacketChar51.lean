import PrimitiveChar51

/-! The variable precision version of the exact fixed.py character.
No fixed-q substitution. Scale is 2^(2q+128), and the final scale is 2^q. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def packetScale (q : ℕ) : Int := 2^q
def internalScale (q : ℕ) : Int := 2^(2*q+128)
def atanScaled (U : Int) (N : ℕ) (u : Int) : Int :=
  ∑ j∈range N, ((-1:Int)^j*(U/((2*(j:Int)+1)*atanPower u j)))
def piScaled (q : ℕ) : Int := 4*(atanScaled (internalScale q) (q+80) 2+atanScaled (internalScale q) (q+80) 3)
def angleScaled (q : ℕ) (x p : Int) := 2*(x%p)*piScaled q/p
def paritySum (U t : Int) (N d : ℕ) : Int :=
  ∑ j∈range N, ((-1:Int)^j*taylorTerm U t (2*j+d))
def charQ (q : ℕ) (x p : Int) : IPair :=
  let U := internalScale q
  let t := angleScaled q x p
  (near (paritySum U t ((q+80)/2+1) 0 *packetScale q) U,
    near (paritySum U t ((q+81)/2) 1 *packetScale q) U)
def decodeQ (q : ℕ) (z : IPair) : ℂ :=
  ⟨(z.1:ℝ)/(2:ℝ)^q,(z.2:ℝ)/(2:ℝ)^q⟩

theorem atanScale_rounding (U : Int) (hU : 0<U) (N : ℕ) (u : Int) (hu : 2≤u) :
    |(atanScaled U N u:ℝ)/(U:ℝ) -
      ∑ j ∈ range N, (-1:ℝ)^j*(1/(u:ℝ))^(2*j+1)/(2*(j:ℝ)+1)| ≤ N/(U:ℝ) := by
  have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have sp : (0:ℝ)<U := by exact_mod_cast hU
  unfold atanScaled
  push_cast
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range N, 1/(U:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [atanPower_eq]
      have dp : 0<(2*(j:Int)+1)*u^(2*j+1) := by positivity
      have h := floor_real U _ dp
      push_cast at h
      have dj : (0:ℝ)<2*(j:ℝ)+1 := by positivity
      rw [show (-1:ℝ)^j*((U/((2*(j:Int)+1)*u^(2*j+1)):Int):ℝ)/(U:ℝ) -
        (-1:ℝ)^j*(1/(u:ℝ))^(2*j+1)/(2*(j:ℝ)+1)=
        (-1:ℝ)^j*(((U/((2*(j:Int)+1)*u^(2*j+1)):Int):ℝ) -
          (U:ℝ)/((2*(j:ℝ)+1)*(u:ℝ)^(2*j+1)))/(U:ℝ) by
          rw [div_pow,one_pow]
          field_simp [sp.ne',up.ne',dj.ne'] <;> ring,
        abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos sp]
      exact div_le_div_of_nonneg_right h sp.le
    _ = _ := by simp [div_eq_mul_inv]


theorem signed_scale_rounding (U : Int) (hU : 0<U) (t : Int) (ht : |(t:ℝ)/(U:ℝ)|≤7)
    (N d : ℕ) :
    |((∑ j∈range N, ((-1:Int)^j*taylorTerm U t (2*j+d)) : Int):ℝ)/(U:ℝ) -
      ∑ j∈range N, (-1:ℝ)^j*trigIdeal ((t:ℝ)/(U:ℝ)) d j|≤64*N/(U:ℝ) := by
  have sp : 0<(U:ℝ) := by exact_mod_cast hU
  push_cast
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j∈range N, 64/(U:ℝ) := by
      apply sum_le_sum
      intro j _
      have hbudget : (budget (2*j+d):ℝ)≤64 := by exact_mod_cast budget_le (2*j+d)
      have e := (taylor_real_error U t hU ht (2*j+d)).trans hbudget
      have eq : idealTerm U t (2*j+d)/(U:ℝ)=trigIdeal ((t:ℝ)/(U:ℝ)) d j :=
        idealTerm_normalized U t hU (2*j+d)
      rw [←eq,show (-1:ℝ)^j*(taylorTerm U t (2*j+d):ℝ)/(U:ℝ)-
        (-1:ℝ)^j*(idealTerm U t (2*j+d)/(U:ℝ))=
        (-1:ℝ)^j*((taylorTerm U t (2*j+d):ℝ)-idealTerm U t (2*j+d))/(U:ℝ) by ring,
        abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos sp]
      exact div_le_div_of_nonneg_right e sp.le
    _ = _ := by simp [div_eq_mul_inv]; ring



/-- Geometric tail lemma, uniform in the cut index. -/
theorem tail_half {f : ℕ→ℝ} {v : ℝ} (hs : HasSum f v) (N : ℕ) (C : ℝ)
    (h : ∀ j, |f (j+N)|≤C*(1/2:ℝ)^j) :
    |v-∑ j∈range N,f j|≤2*C := by
  have e := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at e
  rw [←e,add_sub_cancel_left]
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2<1)).mul_left C
  have b := tsum_of_norm_bounded (f:=fun j=>f (j+N)) g (by simpa only [Real.norm_eq_abs] using h)
  rw [Real.norm_eq_abs] at b
  exact b.trans (by ring_nf <;> exact le_rfl)

theorem atan_tail_scaled (r : ℝ) (hr : 0≤r) (hR : r≤1/2) (N : ℕ) :
    |Real.arctan r-∑ j∈range N,(-1:ℝ)^j*r^(2*j+1)/(2*(j:ℝ)+1)|≤(1/2:ℝ)^(2*N) := by
  let f (j : ℕ) := (-1:ℝ)^j*(r^(2*j+1)/(2*(j:ℝ)+1))
  have hs : HasSum f (Real.arctan r) := by
    have hh : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hr]; linarith
    convert Real.hasSum_arctan hh using 1
    funext j
    simp [f,mul_div_assoc]
  have h := tail_half hs N ((1/2:ℝ)^(2*N+1)) (by
    intro j
    dsimp [f]
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
    have d : (1:ℝ)≤2*((j+N:ℕ):ℝ)+1 := by linarith [show (0:ℝ)≤((j+N:ℕ):ℝ) by positivity]
    calc
      _ ≤ r^(2*(j+N)+1) := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact le_mul_of_one_le_right (by positivity) d
      _ ≤ (1/2:ℝ)^(2*(j+N)+1) := pow_le_pow_left₀ hr hR _
      _ ≤ (1/2:ℝ)^(2*N+1+j) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_add])
  have e : 2*(1/2:ℝ)^(2*N+1)=(1/2:ℝ)^(2*N) := by rw [pow_succ]; ring
  rw [e] at h
  simpa [f,mul_div_assoc] using h

theorem factorial_tail_bound (k : ℕ) :
    (7:ℝ)^(240+k)/((240+k).factorial:ℝ)≤1/(2:ℝ)^(220+k) := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [show 240+(k+1)=240+k+1 by omega,Nat.factorial_succ,pow_succ]
    push_cast
    have h : (14:ℝ)≤(240+k:ℕ)+1 := by push_cast; linarith [show (0:ℝ)≤k by positivity]
    have d : (0:ℝ)<((240+k).factorial:ℝ) := by positivity
    have e : (0:ℝ)<((240+k:ℕ):ℝ)+1 := by positivity
    have t : (7:ℝ)/(((240+k:ℕ):ℝ)+1)≤1/2 := (div_le_iff₀ e).mpr (by linarith)
    calc
      _ = (7:ℝ)^(240+k)/((240+k).factorial:ℝ)*(7/(((240+k:ℕ):ℝ)+1)) := by
        field_simp [d.ne',e.ne'] <;> push_cast <;> ring
      _ ≤ (1/(2:ℝ)^(220+k))*(1/2) := mul_le_mul ih t (by positivity) (by positivity)
      _ = _ := by rw [show 220+(k+1)=220+k+1 by omega,pow_succ]; ring

theorem trig_term_bound (v : ℝ) (hv : 0≤v) (hV : v≤7) (m : ℕ) (hm : 240≤m) :
    v^m/(m.factorial:ℝ)≤1/(2:ℝ)^(m-20) := by
  have e : m=240+(m-240) := by omega
  calc
    _ ≤ (7:ℝ)^m/(m.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hv hV _) (by positivity)
    _ ≤ _ := by
      have h := factorial_tail_bound (m-240)
      rw [←e,show 220+(m-240)=m-20 by omega] at h
      exact h

/-- The first omitted even/odd degree is at least q+81; no parity
assumption on q. -/
theorem trig_tail_q (q : ℕ) (hq : 160≤q) (v : ℝ) (hv : 0≤v) (hV : v≤7) :
    |Real.cos v-∑ j∈range ((q+80)/2+1),(-1:ℝ)^j*trigIdeal v 0 j|≤1/(2:ℝ)^(q+60) ∧
    |Real.sin v-∑ j∈range ((q+81)/2),(-1:ℝ)^j*trigIdeal v 1 j|≤1/(2:ℝ)^(q+60) := by
  have aux (d N : ℕ) (z : ℝ) (hs : HasSum (fun j=>(-1:ℝ)^j*trigIdeal v d j) z)
      (hN : q+81≤2*N+d) :
      |z-∑ j∈range N,(-1:ℝ)^j*trigIdeal v d j|≤1/(2:ℝ)^(q+60) := by
    have h := tail_half hs N (1/(2:ℝ)^(q+61)) (by
      intro j
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      unfold trigIdeal
      rw [abs_of_nonneg (by positivity)]
      refine (trig_term_bound v hv hV _ (by omega)).trans ?_
      calc
        _ ≤ 1/(2:ℝ)^(q+61+j) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by rw [pow_add,div_pow,one_pow]; ring)
    refine h.trans_eq ?_
    rw [show q+61=q+60+1 by omega,pow_succ]
    ring
  exact ⟨aux 0 _ _ (by simpa [trigIdeal,mul_div_assoc] using Real.hasSum_cos v) (by omega),
    aux 1 _ _ (by simpa [trigIdeal,mul_div_assoc] using Real.hasSum_sin v) (by omega)⟩

/-- Simple linear-versus-exponential bound, valid for all q in the
machine packet guard, not an evaluation at finitely many q. -/
theorem q_length_bound (q : ℕ) (hq : 160≤q) : q+81≤2^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 160+(k+1)=160+k+1 by omega,pow_succ]
    omega


private theorem Qpos (q : ℕ) : 0<packetScale q := by unfold packetScale; positivity
private theorem UposQ (q : ℕ) : 0 < internalScale q := by unfold internalScale; positivity
private theorem Qreal (q : ℕ) : (packetScale q:ℝ)=(2:ℝ)^q := by
  unfold packetScale
  push_cast
  rfl
private theorem Ureal (q : ℕ) : (internalScale q:ℝ)=(2:ℝ)^q*(2:ℝ)^q*2^128 := by
  unfold internalScale
  push_cast
  rw [show 2*q=q+q by omega,pow_add,pow_add]
private theorem Qge (q : ℕ) : (1:ℝ)≤(2:ℝ)^q := one_le_pow₀ (by norm_num)

theorem atanScaled_accuracy (q : ℕ) (u : Int) (hu : 2≤u) :
    |(atanScaled (internalScale q) (q+80) u:ℝ)/(internalScale q:ℝ)-Real.arctan (1/(u:ℝ))|≤
      ((q:ℝ)+81)/(internalScale q:ℝ) := by
  have h := atanScale_rounding (internalScale q) (UposQ q) (q+80) u hu
  have up : (2:ℝ)≤u := by exact_mod_cast hu
  have h' := atan_tail_scaled (1/(u:ℝ)) (by positivity)
    ((div_le_iff₀ (by linarith : (0:ℝ)<u)).mpr (by linarith)) (q+80)
  have ht : (1/2:ℝ)^(2*(q+80))≤1/(internalScale q:ℝ) := by
    unfold internalScale
    push_cast
    rw [div_pow,one_pow]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let a := (atanScaled (internalScale q) (q+80) u:ℝ)/(internalScale q:ℝ)
  let b := ∑ j∈range (q+80),(-1:ℝ)^j*(1/(u:ℝ))^(2*j+1)/(2*(j:ℝ)+1)
  let c := Real.arctan (1/(u:ℝ))
  change |a-b|≤_ at h
  change |c-b|≤_ at h'
  change |a-c|≤_
  rw [show a-c=(a-b)-(c-b) by ring]
  refine (abs_sub _ _).trans ((add_le_add h (h'.trans ht)).trans_eq ?_)
  push_cast
  ring

theorem piScaled_accuracy (q : ℕ) (hq : 160≤q) :
    |(piScaled q:ℝ)/(internalScale q:ℝ)-Real.pi|≤8*(2:ℝ)^q/(internalScale q:ℝ) := by
  have a := atanScaled_accuracy q 2 (by decide)
  have b := atanScaled_accuracy q 3 (by decide)
  push_cast at a b
  have len : (q:ℝ)+81≤(2:ℝ)^q := by exact_mod_cast q_length_bound q hq
  let U := (internalScale q:ℝ)
  let A := (atanScaled (internalScale q) (q+80) 2:ℝ)/U-Real.arctan (1/2)
  let B := (atanScaled (internalScale q) (q+80) 3:ℝ)/U-Real.arctan (1/3)
  change |A|≤_ at a
  change |B|≤_ at b
  have e : (piScaled q:ℝ)/U-Real.pi=4*(A+B) := by
    unfold piScaled
    push_cast
    rw [pi_identity]
    dsimp [A,B,U]
    ring
  change |(piScaled q:ℝ)/U-Real.pi|≤_
  rw [e,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have h := mul_le_mul_of_nonneg_left ((abs_add_le A B).trans (add_le_add a b))
    (by norm_num : (0:ℝ)≤4)
  refine h.trans ?_
  have le : ((q:ℝ)+81)/(internalScale q:ℝ)≤(2:ℝ)^q/(internalScale q:ℝ) :=
    div_le_div_of_nonneg_right len (by exact_mod_cast (UposQ q).le)
  dsimp [U] at *
  calc
    _ = 8 * (((q:ℝ)+81)/(internalScale q:ℝ)) := by ring
    _ ≤ 8 * ((2:ℝ)^q/(internalScale q:ℝ)) := mul_le_mul_of_nonneg_left le (by norm_num)
    _ = _ := by ring

theorem angleScaled_accuracy (q : ℕ) (hq : 160≤q) (x p : Int) (hp : 0<p) :
    |(angleScaled q x p:ℝ)/(internalScale q:ℝ)-2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)|≤1/(256*(2:ℝ)^q) ∧
    0≤(angleScaled q x p:ℝ)/(internalScale q:ℝ) ∧ (angleScaled q x p:ℝ)/(internalScale q:ℝ)≤7 := by
  let U := (internalScale q:ℝ)
  let Q := (2:ℝ)^q
  let r := x%p
  let a := (angleScaled q x p:ℝ)/U
  let b := 2*(piScaled q:ℝ)/U*((r:ℝ)/(p:ℝ))
  let c := 2*Real.pi*((r:ℝ)/(p:ℝ))
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have up : 0<U := by dsimp [U]; exact_mod_cast UposQ q
  have qp : 0<Q := by dsimp [Q]; positivity
  have qge : 1≤Q := Qge q
  have rr : 0≤r := Int.emod_nonneg _ hp.ne'
  have rlt : r<p := Int.emod_lt_of_pos _ hp
  have r0 : 0≤(r:ℝ)/(p:ℝ) := div_nonneg (by exact_mod_cast rr) pp.le
  have r1 : (r:ℝ)/(p:ℝ)≤1 := (div_le_one pp).mpr (by exact_mod_cast rlt.le)
  have scale : U=Q*Q*2^128 := Ureal q
  have budget : (16*Q+1)/U≤1/(256*Q) := by
    rw [scale,div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 256*(16*Q+1)≤Q*2^128 := by norm_num; linarith
    nlinarith [mul_le_mul_of_nonneg_right e qp.le]
  have hpi := piScaled_accuracy q hq
  change |(piScaled q:ℝ)/U-Real.pi|≤8*Q/U at hpi
  have piErr : 8*Q/U≤1/256 := by
    have h := (div_le_div_of_nonneg_right (show 8*Q≤16*Q+1 by linarith) up.le).trans budget
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have piPos : 0<piScaled q := by
    have t := (abs_le.mp (hpi.trans piErr)).1
    have t' : 0<(piScaled q:ℝ)/U := by linarith [Real.pi_gt_three]
    have v : (0:ℝ)<piScaled q := by
      by_contra! h
      have hn := div_nonpos_of_nonpos_of_nonneg h up.le
      linarith
    exact_mod_cast v
  have a0 : 0≤a := by
    have h : 0≤angleScaled q x p := Int.ediv_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) rr) piPos.le) hp.le
    exact div_nonneg (by exact_mod_cast h) up.le
  have floor := floor_real (2*r*piScaled q) p hp
  push_cast at floor
  have e : (2:ℝ)*(r:ℝ)*(piScaled q:ℝ)/(p:ℝ)=U*b := by dsimp [b]; field_simp [up.ne',pp.ne'] <;> ring
  rw [e] at floor
  change |(angleScaled q x p:ℝ)-U*b|≤1 at floor
  have ea : |a-b|≤1/U := by
    dsimp [a]
    rw [show (angleScaled q x p:ℝ)/U-b=((angleScaled q x p:ℝ)-U*b)/U by field_simp [up.ne'] <;> ring,
      abs_div,abs_of_pos up]
    exact div_le_div_of_nonneg_right floor up.le
  have eb : |b-c|≤16*Q/U := by
    dsimp [b,c]
    rw [show 2*(piScaled q:ℝ)/U*((r:ℝ)/(p:ℝ))-2*Real.pi*((r:ℝ)/(p:ℝ))=
      2*((piScaled q:ℝ)/U-Real.pi)*((r:ℝ)/(p:ℝ)) by ring,abs_mul,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg r0]
    have hm := mul_le_mul hpi r1 r0 (by positivity : 0≤8*Q/U)
    calc
      _ = 2*(|(piScaled q:ℝ)/U-Real.pi| * ((r:ℝ)/(p:ℝ))) := by ring
      _ ≤ 2*(8*Q/U*1) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by ring
  have tr := abs_add_le (a-b) (b-c)
  rw [show a-b+(b-c)=a-c by ring] at tr
  have err : |a-c|≤1/(256*Q) := tr.trans ((add_le_add ea eb).trans
    ((show 1/U+16*Q/U=(16*Q+1)/U by ring).le.trans budget))
  have cp : c≤2*Real.pi := by dsimp [c]; exact mul_le_of_le_one_right (by positivity) r1
  have bnd : 1/(256*Q)≤1/256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have a7 : a≤7 := by
    have h := (abs_le.mp (err.trans bnd)).2
    linarith [Real.pi_lt_d2]
  refine ⟨?_,a0,a7⟩
  change |a-2*Real.pi*((r:ℝ))/(p:ℝ)|≤_
  convert err using 1 <;> dsimp [c] <;> ring

theorem paritySum_accuracy (q : ℕ) (hq : 160≤q) (t : Int)
    (ht : 0≤(t:ℝ)/(internalScale q:ℝ)) (hT : (t:ℝ)/(internalScale q:ℝ)≤7) :
    |(paritySum (internalScale q) t ((q+80)/2+1) 0:ℝ)/(internalScale q:ℝ)-Real.cos ((t:ℝ)/(internalScale q:ℝ))|≤1/(256*(2:ℝ)^q) ∧
    |(paritySum (internalScale q) t ((q+81)/2) 1:ℝ)/(internalScale q:ℝ)-Real.sin ((t:ℝ)/(internalScale q:ℝ))|≤1/(256*(2:ℝ)^q) := by
  let U := (internalScale q:ℝ)
  let Q := (2:ℝ)^q
  let v := (t:ℝ)/U
  have up : 0<U := by dsimp [U]; exact_mod_cast UposQ q
  have qp : 0<Q := by dsimp [Q]; positivity
  have len : (q:ℝ)+81≤Q := by dsimp [Q]; exact_mod_cast q_length_bound q hq
  have budget (N : ℕ) (hN : N≤q+81) :
      64*(N:ℝ)/U+1/(2:ℝ)^(q+60)≤1/(256*Q) := by
    have l : (N:ℝ)≤Q := (by exact_mod_cast hN : (N:ℝ)≤(q:ℝ)+81).trans len
    have b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤64)) up.le
    have e : U=Q*Q*2^128 := Ureal q
    have c : 64*Q/U+1/(2:ℝ)^(q+60)≤1/(256*Q) := by
      rw [e,pow_add]
      change 64*Q/(Q*Q*2^128)+1/(Q*2^60)≤1/(256*Q)
      field_simp [qp.ne'] <;> norm_num <;> positivity
    linarith
  have h : |(t:ℝ)/(internalScale q:ℝ)|≤7 := by rw [abs_of_nonneg ht]; exact hT
  obtain ⟨c,s⟩ := trig_tail_q q hq _ ht hT
  have aux (N d : ℕ) (z : ℝ) (hN : N≤q+81)
      (htail : |z-∑ j∈range N,(-1:ℝ)^j*trigIdeal v d j|≤1/(2:ℝ)^(q+60)) :
      |(paritySum (internalScale q) t N d:ℝ)/U-z|≤1/(256*Q) := by
    have err := signed_scale_rounding (internalScale q) (UposQ q) t h N d
    let b := ∑ j∈range N,(-1:ℝ)^j*trigIdeal v d j
    let a := (paritySum (internalScale q) t N d:ℝ)/U
    change |a-b|≤_ at err
    change |z-b|≤_ at htail
    change |a-z|≤_
    rw [show a-z=(a-b)-(z-b) by ring]
    exact (abs_sub _ _).trans ((add_le_add err htail).trans (budget N hN))
  exact ⟨aux _ _ _ (by omega) c,aux _ _ _ (by omega) s⟩

theorem variable_near (q : ℕ) (z : Int) :
    |(near (z*packetScale q) (internalScale q):ℝ)/(2:ℝ)^q-(z:ℝ)/(internalScale q:ℝ)|≤1/(2*(2:ℝ)^q) := by
  have h := near_real (z*packetScale q) (internalScale q) (UposQ q)
  push_cast at h
  rw [Qreal] at h
  rw [show (near (z*packetScale q) (internalScale q):ℝ)/(2:ℝ)^q-(z:ℝ)/(internalScale q:ℝ)=
    ((near (z*packetScale q) (internalScale q):ℝ)-(z:ℝ)*(2:ℝ)^q/(internalScale q:ℝ))/(2:ℝ)^q by field_simp [show (2:ℝ)^q≠0 by positivity] <;> ring,
    abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^q)]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by ring)

theorem charQ_accuracy (q : ℕ) (hq : 160≤q) (x p : Int) (hp : 0<p) :
    ‖decodeQ q (charQ q x p)-unitChar x p‖≤1/(2:ℝ)^q := by
  let Q := (2:ℝ)^q
  let U := (internalScale q:ℝ)
  let t := angleScaled q x p
  let a := (t:ℝ)/U
  let b := 2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)
  obtain ⟨e,l,u⟩ := angleScaled_accuracy q hq x p hp
  obtain ⟨r,s⟩ := paritySum_accuracy q hq t l u
  have c : |Real.cos a-Real.cos b|≤|a-b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have d : |Real.sin a-Real.sin b|≤|a-b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  let Z := decodeQ q (charQ q x p)-unitChar x p
  have qp : 0<Q := by dsimp [Q]; positivity
  have budget : 1/(2*Q)+1/(256*Q)+1/(256*Q)≤2/(3*Q) := by field_simp [qp.ne']; norm_num
  have aux (z : Int) (f : ℝ→ℝ)
      (h : |(z:ℝ)/U-f a|≤1/(256*Q)) (lip : |f a-f b|≤|a-b|) :
      |(near (z*packetScale q) (internalScale q):ℝ)/Q-f b|≤2/(3*Q) := by
    have nr := variable_near q z
    let v := (near (z*packetScale q) (internalScale q):ℝ)/Q
    change |v-(z:ℝ)/U|≤_ at nr
    have t1 := (abs_add_le (v-(z:ℝ)/U) ((z:ℝ)/U-f a)).trans (add_le_add nr h)
    rw [show v-(z:ℝ)/U+((z:ℝ)/U-f a)=v-f a by ring] at t1
    have t2 := (abs_add_le (v-f a) (f a-f b)).trans (add_le_add t1 (lip.trans e))
    rw [show v-f a+(f a-f b)=v-f b by ring] at t2
    exact t2.trans budget
  have re : |Z.re|≤2/(3*Q) := aux _ Real.cos r c
  have im : |Z.im|≤2/(3*Q) := aux _ Real.sin s d
  have r2 : Z.re^2≤(2/(3*Q))^2 := by
    rw [←sq_abs Z.re]
    exact pow_le_pow_left₀ (abs_nonneg _) re _
  have i2 : Z.im^2≤(2/(3*Q))^2 := by
    rw [←sq_abs Z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) im _
  have norm2 := Complex.sq_norm Z
  simp only [Complex.normSq_apply,←pow_two] at norm2
  have t2 : ‖Z‖^2≤(1/Q)^2 := by
    rw [norm2]
    have h : 2*(2/(3*Q))^2≤(1/Q)^2 := by field_simp [qp.ne']; norm_num
    linarith
  change ‖Z‖≤1/Q
  by_contra! h
  nlinarith [norm_nonneg Z,show 0<1/Q by positivity]

#print axioms atanScaled_accuracy
#print axioms piScaled_accuracy
#print axioms angleScaled_accuracy
#print axioms paritySum_accuracy
#print axioms variable_near
#print axioms charQ_accuracy

#print axioms atanScale_rounding
#print axioms signed_scale_rounding
#print axioms tail_half
#print axioms atan_tail_scaled
#print axioms factorial_tail_bound
#print axioms trig_term_bound
#print axioms trig_tail_q
#print axioms q_length_bound
end
end GateB.Numerics
