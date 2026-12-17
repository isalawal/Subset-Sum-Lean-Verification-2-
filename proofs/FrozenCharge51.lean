import ConcretePrefix51
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Selective port of Rate50, Algebra50 and FrozenWork50.charged,
on the actual ConcretePrefix51 split and route. The side cost is exactly
the historical Side.cost, including multiplicities and all signed shifts.
The exact mathematical charge is independent of physical trace proof.
No change of the variable work cutoff or the frozen phi. -/
namespace Stage51.Probability.FrozenCharge
open BigOSpeedrun.SubsetSum Stage49.Randomness ConcretePrefix MaskTransport Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

private theorem log_tail20 (r : ℝ) (hr : 0≤r) (hR : r≤1/3) :
    |Real.log ((1+r)/(1-r)) -
      ∑ j ∈ range 20, 2*r^(2*j+1)/(2*(j:ℝ)+1)| ≤ 1/10^18 := by
  have ha : |r| < 1 := by rw [abs_of_nonneg hr]; linarith
  have hp : 0 < 1-r := by linarith
  let f : ℕ → ℝ := fun j => 2*r^(2*j+1)/(2*(j:ℝ)+1)
  have hs : HasSum f (Real.log ((1+r)/(1-r))) := by
    rw [Real.log_div (by linarith : 1+r ≠ 0) hp.ne']
    convert Real.hasSum_log_sub_log_of_abs_lt_one ha using 1
    funext j
    dsimp [f]
    ring
  have e := hs.summable.sum_add_tsum_nat_add 20
  rw [hs.tsum_eq] at e
  change |Real.log ((1+r)/(1-r)) - ∑ j ∈ range 20, f j| ≤ _
  rw [←e,add_sub_cancel_left]
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
      (by norm_num : (1:ℝ)/9 < 1)).mul_left (2*(1/3:ℝ)^41)
  have bound := tsum_of_norm_bounded (f := fun j => f (j+20)) g (by
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    dsimp [f]
    have d : (1:ℝ) ≤ 2*((j+20:ℕ):ℝ)+1 := by linarith [show (0:ℝ) ≤ ((j+20:ℕ):ℝ) by positivity]
    calc
      _ ≤ 2*r^(2*(j+20)+1) := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact le_mul_of_one_le_right (by positivity) d
      _ ≤ 2*(1/3:ℝ)^(2*(j+20)+1) := by gcongr
      _ = _ := by
        rw [show 2*(j+20)+1=41+2*j by omega,pow_add,pow_mul]
        norm_num
        ring)
  rw [Real.norm_eq_abs] at bound
  exact bound.trans (by norm_num)

/-- Exact rational upper log enclosure sufficient for the historical
signed-shift exponent. The lower log(2) enclosure is proved by the
same finite odd series. No decimal floating point oracle. -/
theorem shift_upper :
    Real.log (2000000/1994019) ≤ (4320843486/10^12)*Real.log 2 ∧
    Real.log (1994019/5981) ≤ (8381076723571/10^12)*Real.log 2 := by
  have h0 := log_tail20 (1/3) (by norm_num) (by norm_num)
  have h1 := log_tail20 (5981/3994019) (by norm_num) (by norm_num)
  have h2 := log_tail20 (462883/3525155) (by norm_num) (by norm_num)
  rw [show (1+1/3:ℝ)/(1-1/3)=2 by norm_num] at h0
  rw [show (1+5981/3994019:ℝ)/(1-5981/3994019)=2000000/1994019 by norm_num] at h1
  rw [show (1+462883/3525155:ℝ)/(1-462883/3525155)=1994019/1531136 by norm_num] at h2
  have lo := (abs_le.mp h0).1
  have hi := (abs_le.mp h1).2
  have hj := (abs_le.mp h2).2
  have hlog2 : (6931471805599453:ℝ)/10^16 ≤ Real.log 2 := by
    norm_num [Finset.sum_range_succ] at lo
    linarith only [lo]
  have hA : Real.log (2000000/1994019) ≤ (29949804799382:ℝ)/10^16 := by
    norm_num [Finset.sum_range_succ] at hi
    linarith only [hi]
  have hB : Real.log (1994019/1531136) ≤ (2641422565201618:ℝ)/10^16 := by
    norm_num [Finset.sum_range_succ] at hj
    linarith only [hj]
  have hC : Real.log (1994019/5981) = 8*Real.log 2+Real.log (1994019/1531136) := by
    rw [show (1994019:ℝ)/5981=2^8*(1994019/1531136) by norm_num,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  constructor
  · linarith only [hA,hlog2]
  · rw [hC]
    linarith only [hB,hlog2]

def phi (n : Nat) := (1576660232*n+99999999999)/100000000000
def high (n : Nat) := 2^(primary n+(n+1)/2+phi n)
def pairCost (n : Nat) := 2^(2*((n+1)/2)+2*phi n+n/100000000)

theorem signed_shift_bound {n m k : Nat} (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    m.choose k*2^k ≤ 2^phi n := by
  have hkm : k≤m := by omega
  have hbin : m.choose k*5981^k*1994019^(m-k)≤2000000^m := by
    have ht : (2000000:Nat)^m=∑ i∈range (m+1), (5981:Nat)^i*1994019^(m-i)*m.choose i := by
      rw [show (2000000:Nat)=5981+1994019 by decide,add_pow]
      simp
    rw [ht]
    simpa [mul_comm,mul_left_comm,mul_assoc] using
      (single_le_sum (f:=fun i => (5981:Nat)^i*1994019^(m-i)*m.choose i)
        (fun i _ => Nat.zero_le _) (show k∈range (m+1) from mem_range.mpr (by omega)))
  have hp : 0<(m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hc : (m.choose k:ℝ)*5981^k*1994019^(m-k)≤2000000^m := by exact_mod_cast hbin
  have hh := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hkm] at hh
  have hlog : Real.log (m.choose k:ℝ) + (k:ℝ)*Real.log 2 ≤
      (m:ℝ)*Real.log (2000000/1994019)+(k:ℝ)*(Real.log (1994019/5981)+Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
    linarith only [hh]
  have hm' : (1000:ℝ)*m≤487*n := by exact_mod_cast (show 1000*m≤487*n by omega)
  have hk' : (2000000:ℝ)*k≤5981*m := by exact_mod_cast (show 2000000*k≤5981*m by omega)
  have hphi : (1576660232:ℝ)*n≤100000000000*(phi n:ℝ) := by
    exact_mod_cast (show 1576660232*n≤100000000000*phi n by unfold phi; omega)
  have ht : (m:ℝ)*(4320843486/10^12)+(k:ℝ)*(8381076723571/10^12+1)≤phi n := by
    linarith only [hm',hk',hphi,show (0:ℝ)≤n by positivity]
  have hl := mul_le_mul_of_nonneg_right ht (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hu := mul_le_mul_of_nonneg_left shift_upper.1 (show 0≤(m:ℝ) by positivity)
  have hv := mul_le_mul_of_nonneg_left shift_upper.2 (show 0≤(k:ℝ) by positivity)
  have he : Real.log ((m.choose k:ℝ)*2^k)≤Real.log ((2:ℝ)^phi n) := by
    rw [Real.log_mul hp.ne' (by positivity),Real.log_pow,Real.log_pow]
    linarith only [hlog,hl,hu,hv]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp he

/-- The original full ordinary-side count, lifted residues and signed
shifts; neither accepted entries nor distinct final witnesses. -/
def sideCost (w : Nat → Int) (A R B : Finset Nat) (k : Nat) : Nat :=
  support w A*(A.card+1)*(support w R*(R.card+1)*(B.card.choose k*2^k))

def leftTail (n : Nat) := Ico (2*Stage49.RAM.middle n) (n/2+Stage49.RAM.middle n)
def rightTail (n : Nat) := Ico (n/2+Stage49.RAM.middle n) n

def leftCost {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) :=
  sideCost (weights x u) (maskOf a) (leftTail n) (opposite (Stage49.RAM.middle n) (maskOf a))
    (5981*Stage49.RAM.middle n/2000000)
def rightCost {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) :=
  sideCost (weights x u) (opposite (Stage49.RAM.middle n) (maskOf a)) (rightTail n) (maskOf a)
    (5981*Stage49.RAM.middle n/2000000)

def canonicalFactor {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) :=
  2^primary n*(leftCost x u a+rightCost x u a)+
    leftCost x u a*rightCost x u a*(3*(x.bits+10*n))

private theorem support_upper (w : Nat → Int) (A : Finset Nat) :
    support w A≤2^A.card := card_image_le.trans_eq (card_powerset A)

private theorem side_upper {n m k M : Nat} (hn : 2^256≤n)
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (w : Nat → Int) (A R B : Finset Nat) (ha : A.card=m) (hb : B.card=m)
    (hr : R.card≤(n+1)/2-m) (hM : support w A≤M) :
    sideCost w A R B k≤M*n^4*2^((n+1)/2-m)*2^phi n := by
  have ht := (support_upper w R).trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hr)
  have hh := LossBudget.huge hn
  have hm' : m≤n := by omega
  have h1 : A.card+1≤n^2 := by rw [ha]; nlinarith
  have h2 : R.card+1≤n^2 := by
    have h3 : R.card≤n := by omega
    nlinarith
  unfold sideCost
  rw [hb]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hM h1)
    (Nat.mul_le_mul (Nat.mul_le_mul ht h2) (signed_shift_bound hm hk))).trans_eq (by ring)

private theorem absorb {n : Nat} (hn : 2^256≤n) :
    n^100*(high n+pairCost n)≤2^primary n*(2*2^secondary n)*2^(digits n-n/2000000) := by
  have h := LossBudget.huge hn
  have hg : n^100≤2^((n/1000000000000)*100) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (LossBudget.growth hn) _
  let M := 2^(primary n+secondary n+(digits n-n/2000000))
  have hi : n^100*high n≤M := by
    apply (Nat.mul_le_mul_right (high n) hg).trans
    unfold M high
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold phi primary digits secondary
    omega
  have hp : n^100*pairCost n≤M := by
    apply (Nat.mul_le_mul_right (pairCost n) hg).trans
    unfold M pairCost
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold phi primary digits secondary
    omega
  rw [mul_add]
  refine (Nat.add_le_add hi hp).trans_eq ?_
  unfold M
  rw [pow_add,pow_add]
  ring

private theorem combine {n m b M q L R : Nat} (hn : 2^256≤n) (hm : m=487*n/1000)
    (hb : b<2^(n/100000000)) (hM : M≤2^m) (hq : q*M≤2*2^m)
    (hl : L≤M*n^4*2^((n+1)/2-m)*2^phi n)
    (hr : R≤M*n^4*2^((n+1)/2-m)*2^phi n) :
    q*(2^primary n*(L+R)+L*R*(3*(b+10*n)))≤n^12*(high n+pairCost n) := by
  let W := 2^((n+1)/2+phi n)
  have hh := LossBudget.huge hn
  have he : 2^m*2^((n+1)/2-m)*2^phi n=W := by
    rw [←pow_add,Nat.add_sub_of_le (by omega),←pow_add]
  have lim : R≤n^4*W := by
    apply hr.trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))).trans_eq
    rw [←he]; ring
  have bound (c : Nat) (h : c≤M*n^4*2^((n+1)/2-m)*2^phi n) : q*c≤n^5*W := by
    apply (Nat.mul_le_mul_left q h).trans
    simp only [←Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq))).trans
    rw [←he]
    calc
      _≤n*2^m*n^4*2^((n+1)/2-m)*2^phi n := by gcongr; omega
      _=_ := by ring
  have hb' : 3*(b+10*n)≤n^3*2^(n/100000000) := by
    have hl : 3*(1+10*n)≤n^3 := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2≤3))
      nlinarith
    have he' : 1≤2^(n/100000000) := Nat.pow_pos (by decide)
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    nlinarith
  rw [mul_add,mul_add (n^12)]
  apply Nat.add_le_add
  · rw [mul_left_comm q,mul_add q]
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add (bound _ hl) (bound _ hr))).trans
    have hpow : 2*n^5≤n^12 := by
      apply (Nat.mul_le_mul_right _ (by omega : 2≤n)).trans
      rw [mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    rw [←two_mul,←mul_assoc 2]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hpow)).trans_eq
    unfold high W
    rw [Nat.add_assoc (primary n),pow_add (2:Nat) (primary n)]
    ring
  · rw [←Nat.mul_assoc q,←Nat.mul_assoc q]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (bound _ hl) lim) hb').trans_eq
    have he' : pairCost n=W*W*2^(n/100000000) := by
      unfold W pairCost
      rw [←pow_add,←pow_add]
      congr 1
      omega
    rw [he']; ring

/-- Exact frozen charged-work bound, for the concrete cut and actual
non-direct route. In particular q is not an independently selected
upper bound on the number of trials. -/
theorem canonical_charge {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (hb : x.bits<2^(n/100000000)) (u : List Nat) (a : List Bool)
    (ha : cutGood x u a=true) (direct : List Nat → List Bool → Bool)
    (q : Nat) (hq : actualRoute x direct u a=.inr q) :
    1024*(n+1)*q*canonicalFactor x u a≤2^primary n*(2*2^secondary n)*2^(digits n-n/2000000) := by
  let m := Stage49.RAM.middle n
  let k := 5981*m/2000000
  let A := maskOf a
  let B := opposite m A
  let M := supportCount x u a
  have hm : m=487*n/1000 := rfl
  obtain ⟨hl,hc,_⟩ := of_decide_eq_true ha
  have hA : A∈exactLayer (2*m) m := by
    apply mem_powersetCard.mpr
    exact ⟨by simpa only [hl] using mask_range a,(mask_card a).trans hc⟩
  have hB := opposite_mem m hA
  have hAc := (mem_powersetCard.mp hA).2
  have hBc := (mem_powersetCard.mp hB).2
  have hM : M≤2^m := max_le
    ((support_upper _ _).trans_eq (by rw [hAc])) ((support_upper _ _).trans_eq (by rw [hBc]))
  have eq : q=rowTrials n (reps x u a) := by
    unfold actualRoute at hq
    split at hq
    · contradiction
    · exact (Sum.inr.inj hq).symm
  have rbound : reps x u a*M≤2*2^m := by
    change ((2^m+M-1)/M)*M≤_
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have hL : (leftTail n).card≤(n+1)/2-m := by
    unfold leftTail m
    rw [Nat.card_Ico]
    omega
  have hR : (rightTail n).card≤(n+1)/2-m := by
    unfold rightTail m
    rw [Nat.card_Ico]
    omega
  have hleft : leftCost x u a≤M*n^4*2^((n+1)/2-m)*2^phi n :=
    side_upper hn hm rfl _ A _ B hAc hBc hL (le_max_left _ _)
  have hright : rightCost x u a≤M*n^4*2^((n+1)/2-m)*2^phi n :=
    side_upper hn hm rfl _ B _ A hBc hAc hR (le_max_right _ _)
  have bound := combine hn hm hb hM rbound hleft hright
  have hh := LossBudget.huge hn
  have h1 : n+1≤n^2 := by nlinarith
  have h2 : targets n≤n^3 := by
    have hT := (tie_range (by omega : 1≤n)).2.2
    exact hT.trans (by nlinarith [Nat.mul_le_mul_right (n^2) (show 25≤n by omega)])
  have h3 : 1024*(n+1)*(targets n*(n+1))*n^12≤n^20 := by
    apply (Nat.mul_le_mul_right (n^12) (Nat.mul_le_mul
      (Nat.mul_le_mul (show 1024≤n by omega) h1) (Nat.mul_le_mul h2 h1))).trans_eq
    ring
  apply le_trans _ (absorb hn)
  rw [eq,rowTrials]
  calc
    _=1024*(n+1)*(targets n*(n+1))*n^12*(reps x u a*canonicalFactor x u a) := by ring
    _≤n^20*(n^12*(high n+pairCost n)) := Nat.mul_le_mul h3 bound
    _≤_ := by
      rw [←mul_assoc,←pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms shift_upper
#print axioms signed_shift_bound
#print axioms canonical_charge
end
end Stage51.Probability.FrozenCharge
