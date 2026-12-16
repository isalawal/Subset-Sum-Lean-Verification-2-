import Sweep
namespace Stage47.Fast
open Finset Stage46
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def S : ℕ := 10000000000000000000000000000000000000000
def term (u i n : ℕ) := (u^i*S)/(S^i*n)
def vv (n : ℕ) := (n : ℤ)
theorem sReal : (S:ℝ) = D := by norm_num [S,D]

theorem term_error (u i n : ℕ) (hn : 0 < n) :
    |(val u)^i/(n:ℝ) - val (term u i n)| ≤ val 1 := by
  have hD : 0 < S := by decide
  have hd : (0:ℤ) < ↑(S^i*n) := by positivity
  have ht : ((term u i n : ℕ) : ℤ) = ↑(u^i*S) / (↑(S^i*n):ℤ) := by
    unfold term
    exact Int.natCast_ediv _ _
  have e : val (↑(u^i*S)) / ↑(↑(S^i*n):ℤ) = (val u)^i/(n:ℝ) := by
    unfold val; push_cast
    rw [sReal]
    have := dr
    field_simp
    rw [div_pow]
    field_simp [ne_of_gt dr] <;> ring
  have l := (rounded (↑(u^i*S)) hd).1
  have r : (↑(u^i*S):ℤ) < (↑(term u i n) + 1) * (↑(S^i*n):ℤ) := by
    rw [ht]; exact Int.lt_ediv_add_one_mul_self _ hd
  rw [← ht,e] at l
  rw [abs_of_nonneg (sub_nonneg.mpr l),sub_le_iff_le_add',← val_add,← e]
  rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<↑(↑(S^i*n):ℤ))]
  unfold val
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast r.le) dr.le

def signedSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => signedSum f n + f n
theorem series_error (f : ℕ → ℤ) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, |g i - val (f i)| ≤ val 1) :
    |(∑ i ∈ range n, g i) - val (signedSum f n)| ≤ val n := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih =>
    rw [sum_range_succ,signedSum,val_add,Nat.cast_succ,val_add,
      add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega)))

def expSum (u : ℕ) := ns (fun i => term u i i.factorial) 26
def logSum (u : ℕ) := ns (fun i => term u (i+1) (i+1)) 64
theorem ns_error (f : ℕ → ℕ) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, |g i - val (f i)| ≤ val 1) :
    |(∑ i ∈ range n, g i) - val (ns f n)| ≤ val n := by
  have e : (ns f n : ℤ) = signedSum (fun i => f i) n := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [ns,signedSum,Nat.cast_add,ih]
  rw [e]
  exact series_error _ _ n h

theorem fast_exp_error (u : ℕ) (h : val u ≤ 1/2) :
    |Real.exp (val u) - val (expSum u)| ≤ val 1000100 := by
  have hu : 0 ≤ val u := by unfold val; have := dr; positivity
  have t := exponential_remainder _ (by rwa [abs_of_nonneg hu] : |val u| ≤ 1/2) 26 (by decide)
  have s := ns_error (fun i => term u i i.factorial) (fun i => val u ^ i / i.factorial) 26
    (fun i _ => term_error u i _ (Nat.factorial_pos _))
  refine (abs_sub_le _ _ _).trans ((add_le_add t s).trans ?_)
  norm_num [val,D,Nat.factorial]

theorem fast_log_error (u : ℕ) (h : val u ≤ 1/2) :
    |(-Real.log (1-val u)) - val (logSum u)| ≤ val 2000000000000000000000 := by
  have hu : 0 ≤ val u := by unfold val; have := dr; positivity
  have t := Real.abs_log_sub_add_sum_range_le (by rw [abs_of_nonneg hu]; linarith : |val u| < 1) 64
  have s := ns_error (fun i => term u (i+1) (i+1))
    (fun i => val u ^ (i+1) / ((i:ℝ)+1)) 64 (fun i _ => by simpa using term_error u (i+1) (i+1) (by omega))
  rw [abs_sub_comm]
  unfold logSum
  rw [sub_neg_eq_add]
  have b : |val u|^(64+1)/(1-|val u|) ≤ (1/2:ℝ)^65*2 := by
    rw [abs_of_nonneg hu]
    have p : 0 < 1-val u := by linarith
    rw [div_le_iff₀ p]
    exact (pow_le_pow_left₀ hu h 65).trans (by linarith)
  have e := (abs_add_le _ _).trans (add_le_add (t.trans b) (by rw [abs_sub_comm]; exact s :
    |val (ns (fun i => term u (i+1) (i+1)) 64) -
      (∑ i ∈ range 64, val u^(i+1)/((i:ℝ)+1))| ≤ val 64))
  rw [add_comm _ (Real.log _),add_assoc,add_sub_cancel] at e
  rw [add_comm]
  exact e.trans (by norm_num [val,D])
def sinSum (u d : ℕ) := signedSum (fun i =>
  let n := 2*i+d
  (-1)^i * (term u n n.factorial : ℤ)) 40

theorem sinSum_ok (u d : ℕ) :
    |(∑ i ∈ range 40, (-1)^i*trigTerm (val u) d i) - val (sinSum u d)| ≤ val 40 := by
  apply series_error
  intro i _
  dsimp only [trigTerm]
  rw [show ∀ n k : ℤ, val (n*k) = (n:ℝ)*val k from by intros; simp [val,mul_div_assoc]]
  push_cast
  rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact term_error u _ _ (Nat.factorial_pos _)

theorem cos_error (u : ℕ) (h : val u ≤ 2) :
    |Real.cos (val u) - val (sinSum u 0)| ≤ val 41 := by
  have t := cos_enclosure (val u) (by have := dr; unfold val; positivity) h
  refine (abs_sub_le _ _ _).trans ((add_le_add t (sinSum_ok u 0)).trans ?_)
  norm_num [val,D,Nat.factorial]
theorem sin_error (u : ℕ) (h : val u ≤ 2) :
    |Real.sin (val u) - val (sinSum u 1)| ≤ val 41 := by
  have t := sin_enclosure (val u) (by have := dr; unfold val; positivity) h
  refine (abs_sub_le _ _ _).trans ((add_le_add t (sinSum_ok u 1)).trans ?_)
  norm_num [val,D,Nat.factorial]

#print axioms fast_exp_error
#print axioms fast_log_error
#print axioms cos_error
#print axioms sin_error
end Stage47.Fast
