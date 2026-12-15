import TailReplay
import Strip

noncomputable section
open Complex Finset Filter
open scoped Real Topology
namespace Stage46
set_option maxHeartbeats 1000000

def node (N j : ℕ) : ℝ := T * j / N
def grid (N : ℕ) (H : ℂ → ℂ) : ℂ :=
  (∑ j ∈ range N, H (node N j)) / N

private theorem root_iff (N : ℕ) (hn : 0 < N) (k : ℤ) :
    wave k ((T : ℂ) / N) = 1 ↔ (N : ℤ) ∣ k := by
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [wave,Complex.exp_eq_one_iff]
  unfold T
  push_cast
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have h : (k : ℂ) = (N : ℂ) * m := by
      apply mul_right_cancel₀ (show (2 : ℂ) * Real.pi * I ≠ 0 from
        mul_ne_zero (mul_ne_zero two_ne_zero hp) I_ne_zero)
      calc
        _ = (k * I * (2 * Real.pi / N)) * N := by field_simp <;> ring
        _ = _ := by rw [hm]; ring
    exact_mod_cast h
  · rintro ⟨m,rfl⟩
    refine ⟨m,?_⟩
    push_cast
    field_simp <;> ring

theorem sampled_wave (N : ℕ) (hn : 0 < N) (k : ℤ) :
    (∑ j ∈ range N, wave k (node N j)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  let z := wave k ((T : ℂ)/N)
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hj (j : ℕ) : wave k (node N j) = z^j := by
    unfold z node wave
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hz : z^N = 1 := by
    rw [← hj]
    have he : node N N = T := mul_div_cancel_right₀ _ (by positivity)
    rw [he,wave]
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    unfold T; push_cast; ring
  simp_rw [hj]
  by_cases h : (N : ℤ) ∣ k
  · have he : z = 1 := (root_iff N hn k).mpr h
    simp [h,he]
  · rw [if_neg h]
    exact SubsetSumTransfer.grid_geom_zero z N hz (mt (root_iff N hn k).mp h)

variable {H : ℂ → ℂ} {h M : ℝ}

theorem all_aliases (A : Strip H h M) (N : ℕ) (hn : 0 < N) :
    HasSum (fun k : ℤ => coeff H ((N : ℤ)*k)) (grid N H) := by
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : HasSum (fun k : ℤ => ∑ j ∈ range N, coeff H k * wave k (node N j))
      (∑ j ∈ range N, H (node N j)) :=
    hasSum_sum (f := fun j k => coeff H k * wave k (node N j))
      (fun j _ => fourier_equality A (node N j))
  let G (k : ℤ) := if (N : ℤ) ∣ k then coeff H k else 0
  have hg : HasSum G (grid N H) := by
    have e : G = fun k : ℤ => (∑ j ∈ range N, coeff H k * wave k (node N j)) / N := by
      funext k
      rw [← Finset.mul_sum, sampled_wave N hn]
      unfold G
      split <;> simp [hn']
    rw [e]
    exact hs.div_const _
  have inj : Function.Injective (fun k : ℤ => (N : ℤ)*k) :=
    fun _ _ he => mul_left_cancel₀ hN he
  have hh : HasSum (G ∘ (fun k : ℤ => (N : ℤ)*k)) (grid N H) := by
    refine (inj.hasSum_iff ?_).mpr hg
    intro k hk
    exact if_neg (fun h => hk (by obtain ⟨j,rfl⟩ := h; exact ⟨j,rfl⟩))
  simpa [Function.comp_def,G] using hh

def plus (H : ℂ → ℂ) (N j : ℕ) := coeff H ((N : ℤ) * (j+1 : ℕ))
def minus (H : ℂ → ℂ) (N j : ℕ) := coeff H (-((N : ℤ) * (j+1 : ℕ)))

theorem alias_expansion (A : Strip H h M) (N : ℕ) (hn : 0 < N) :
    HasSum (fun j : ℕ => plus H N j + minus H N j) (grid N H - coeff H 0) := by
  have s := (all_aliases A N hn).nat_add_neg
  have t := (hasSum_nat_add_iff' 1).mpr s
  simp only [sum_range_one,Nat.cast_zero,mul_zero,neg_zero] at t
  rw [show grid N H + coeff H 0 - (coeff H 0 + coeff H 0) =
    grid N H - coeff H 0 by ring] at t
  simpa only [plus,minus,mul_neg] using t

theorem trapezoid (A : Strip H h M) (N : ℕ) (hn : 0 < N) :
    ‖grid N H - coeff H 0‖ ≤ 2*M/(Real.exp (h*N)-1) := by
  apply SubsetSumTransfer.analytic_strip_tail _ (plus H N) (minus H N) _ _
    A.bound (mul_pos A.width (by positivity))
  · intro j
    unfold plus
    refine (coefficient_bound A _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ N*((j:ℝ)+1))]
    congr 2
    ring
  · intro j
    unfold minus
    refine (coefficient_bound A _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ N*((j:ℝ)+1))]
    congr 2
    ring
  · intro ε he
    obtain ⟨L,hL⟩ := (Metric.tendsto_nhds.mp
      (alias_expansion A N hn).tendsto_sum_nat ε he).exists
    exact ⟨L,by rw [← dist_eq_norm,dist_comm]; exact hL.le⟩

#print axioms sampled_wave
#print axioms all_aliases
#print axioms alias_expansion
#print axioms trapezoid
end Stage46
