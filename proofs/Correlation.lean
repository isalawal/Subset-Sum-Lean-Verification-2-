import Inputs
namespace Stage47
open Finset Stage46
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def ns (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ns f n + f n
def dot (n f g i : ℕ) := ns (fun j => get f ((i+j)%n) * get g j) n
def radius : ℤ := 500000000000000000000000000000
def corr (n f g i : ℕ) :=
  let v : ℤ := dot n f g i
  let d := (n:ℤ)*D
  widen ⟨v/d,up v d,true⟩ radius
def cGuess (c i : ℕ) := guess c i 0 600000000000000000000000000000
def hGuess (h i : ℕ) := guess h i 0 6000000000000000000000000000000
def hBox (n f g u v i : ℕ) :=
  sub (add (corr n u g i) (corr n f v i)) (mul (whole 8) (corr n f g i))
def corrCheck (n f g u v c h i : ℕ) :=
  fits (corr n f g i) (cGuess c i) && fits (hBox n f g u v i) (hGuess h i)
noncomputable def avg (n : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range n, f j) / (n:ℝ)
noncomputable def realCorr (n : ℕ) (f g : ℕ → ℝ) (i : ℕ) :=
  avg n fun j => f ((i+j)%n) * g j
noncomputable def mid (t i : ℕ) := val (get t i)

theorem ns_ok (f : ℕ → ℕ) (n : ℕ) : ns f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [ns]
  | succ n ih => rw [ns,ih,sum_range_succ]

theorem mid_error {t i : ℕ} {x : ℝ} (h : Holds (raw t i) x) :
    |x-mid t i| ≤ 1/100000000000000 ∧ |mid t i| ≤ 2300 := by
  obtain ⟨l,r⟩ := h rfl
  change val (↑(get t i)-0-100000000000000000000000000) ≤ x at l
  change x ≤ val (↑(get t i)-0+100000000000000000000000000) at r
  simp only [sub_zero,val_add,val_sub] at l r
  have k : val 100000000000000000000000000 = 1/100000000000000 := by norm_num [val,D]
  rw [k] at l r
  unfold mid
  constructor
  · rw [abs_le]; constructor <;> linarith
  · have hg : get t i < 2^144 := Nat.mod_lt _ (by decide)
    have hb : val ↑(get t i) ≤ val (2^144) := leVal (by exact_mod_cast hg.le)
    rw [abs_of_nonneg (show 0 ≤ val ↑(get t i) by unfold val; have := dr; positivity)]
    exact hb.trans (by norm_num [val,D])

theorem product_error {t s i j : ℕ} {x y : ℝ}
    (hx : Holds (raw t i) x) (hy : Holds (raw s j) y) :
    |x*y-mid t i * mid s j| ≤ val radius := by
  obtain ⟨a,b⟩ := mid_error hx
  obtain ⟨c,d⟩ := mid_error hy
  have u : |y| ≤ 2301 := by
    have h := abs_add_le (y-mid s j) (mid s j)
    rw [sub_add_cancel] at h
    linarith
  rw [show x*y-mid t i*mid s j = (x-mid t i)*y+mid t i*(y-mid s j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul a u (abs_nonneg _) (by norm_num))
    (mul_le_mul b c (abs_nonneg _) (by norm_num))).trans (by norm_num [val,D,radius])

theorem avg_error {n : ℕ} (hn : 0 < n) {f g : ℕ → ℝ} {b : ℝ}
    (h : ∀ j < n, |f j - g j| ≤ b) : |avg n f - avg n g| ≤ b := by
  unfold avg
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (show (0:ℝ)<n by positivity),
    div_le_iff₀ (show (0:ℝ)<n by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun j hj => h j (mem_range.mp hj))).trans_eq (by simp [mul_comm]))

theorem corr_ok {n t s : ℕ} (hn : 0 < n) {f g : ℕ → ℝ}
    (hf : ∀ i < n, Holds (raw t i) (f i)) (hg : ∀ i < n, Holds (raw s i) (g i))
    (i : ℕ) : Holds (corr n t s i) (realCorr n f g i) := by
  apply widen_ok (x := realCorr n (mid t) (mid s) i)
  · intro _
    have hn' : 0 < (n:ℤ)*D := mul_pos (by positivity) dpos
    have eq : realCorr n (mid t) (mid s) i = val ↑(dot n t s i)/↑((n:ℤ)*D) := by
      unfold realCorr avg mid val dot
      rw [ns_ok]
      push_cast
      rw [sum_div,sum_div,sum_div]
      apply sum_congr rfl
      intro j _
      have := dr
      field_simp <;> (left; ring)
    rw [eq]
    exact rounded _ hn'
  · apply avg_error hn
    intro j hj
    exact product_error (hf _ (Nat.mod_lt _ hn)) (hg j hj)
#print axioms corr_ok
end Stage47
