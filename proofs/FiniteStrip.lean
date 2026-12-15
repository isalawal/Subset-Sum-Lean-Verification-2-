import Polynomials
import Sector
import Aliases

noncomputable section
namespace Stage46
open Complex Finset
set_option maxHeartbeats 1000000

private theorem off_mode (P : ℕ) (hp : 16 < P) (x : ℂ)
    (m : ℤ) (hm : ¬ (P : ℤ) ∣ m) :
    (∑ i ∈ range P, wave m (x + node P i)) = 0 := by
  have h (i : ℕ) : wave m (x + node P i) = wave m x * wave m (node P i) := by
    rw [wave,wave,wave,mul_add,Complex.exp_add]
  simp_rw [h]
  rw [← Finset.mul_sum,sampled_wave P (by omega),if_neg hm,mul_zero]

/-- Centering survives a complex shift of the high filter. -/
theorem centered (P : ℕ) (hp : 16 < P) (a b : Fin 16 → ℝ) (x : ℂ) :
    (∑ i : Fin P, poly a b (x + node P i.val)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => poly a b (x + node P i)) P]
  unfold poly
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  let m : ℤ := j.val + 1
  have hm : ¬ (P : ℤ) ∣ m := by
    intro h
    have := Int.le_of_dvd (by unfold m; omega : 0 < m) h
    unfold m at this
    omega
  let y (i : ℕ) := ((j.val:ℂ)+1)*(x + node P i)
  have cp (i : ℕ) : 2*cos (y i) = wave m (x + node P i) + wave (-m) (x + node P i) := by
    rw [two_cos,wave,wave]
    unfold y m
    push_cast
    ring_nf
  have sp (i : ℕ) : 2*sin (y i) =
      (wave (-m) (x + node P i) - wave m (x + node P i))*I := by
    rw [two_sin,wave,wave]
    unfold y m
    push_cast
    ring_nf
  have hm' : ¬ (P:ℤ) ∣ -m := by simpa using hm
  have c : (∑ i ∈ range P, cos (y i)) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    rw [Finset.mul_sum]
    simp_rw [cp]
    rw [Finset.sum_add_distrib,off_mode P hp x m hm,off_mode P hp x _ hm',add_zero,mul_zero]
  have s : (∑ i ∈ range P, sin (y i)) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    rw [Finset.mul_sum]
    simp_rw [sp]
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,off_mode P hp x m hm,
      off_mode P hp x _ hm',sub_zero,zero_mul,mul_zero]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,c,s,mul_zero,mul_zero,add_zero]

def shifted (P : ℕ) (a b c d : Fin 16 → ℝ) (x : ℂ) (i : Fin P) : ℂ :=
  poly a b (x + node P i.val) + poly c d (node P i.val)

/-- Apply the sector estimate to the actual finite sums. The coefficients
    of r and s may differ. No zero-mean or pointwise hypotheses remain. -/
theorem finite_sector (P : ℕ) (hp : 16 < P) (a b c d : Fin 16 → ℝ)
    (x : ℂ) (h l : ℝ) (hx : |x.im| ≤ h) (hl : 0 ≤ l)
    (ht : l * envelope a b h Real.sinh < Real.pi / 2) :
    let v := shifted P a b c d x
    let w := fun i => exp (l * v i)
    let B := Real.cos (l * envelope a b h Real.sinh)
    (P : ℝ) * B ≤ (∑ i, w i).re ∧
    ‖(∑ i, w i * v i)/(∑ i, w i)‖ ≤
      (envelope a b h Real.cosh + envelope c d 0 Real.cosh)/B := by
  intro v w B
  haveI : NeZero P := ⟨by omega⟩
  have r (i : Fin P) := poly_strip a b (x + node P i.val) h (by simpa using hx)
  have s (i : Fin P) := poly_strip c d (node P i.val) 0 (by simp)
  have hs (i : Fin P) : (poly c d (node P i.val)).im = 0 := by
    have hh := (s i).2
    simpa [envelope] using hh
  have bound (i : Fin P) : ‖v i‖ ≤ envelope a b h Real.cosh + envelope c d 0 Real.cosh :=
    (norm_add_le _ _).trans (add_le_add (r i).1 (s i).1)
  have ang (i : Fin P) : |((l:ℂ)*v i).im| ≤ l * envelope a b h Real.sinh := by
    simp only [v,shifted,mul_im,ofReal_im,ofReal_re,add_im,hs,add_zero,zero_mul,
      abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (r i).2 hl
  have pos : 0 < B :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg _).trans (ang 0),Real.pi_pos],ht⟩
  have ph (i : Fin P) : B ≤ Real.cos ((l:ℂ)*v i).im := by
    change Real.cos (l * envelope a b h Real.sinh) ≤ Real.cos ((l:ℂ)*v i).im
    rw [← Real.cos_abs ((l:ℂ)*v i).im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (ang i)
  have hzero : (∑ i, ((l:ℂ)*v i).re) = 0 := by
    have low := centered P hp c d 0
    simp only [zero_add] at low
    rw [← Complex.re_sum,← Finset.mul_sum]
    unfold v shifted
    rw [Finset.sum_add_distrib,centered P hp,low,add_zero,mul_zero,zero_re]
  simpa only [Fintype.card_fin,w] using sector_bounds (fun i => (l:ℂ)*v i) v B _
    pos ((norm_nonneg _).trans (bound 0)) ph bound hzero

#print axioms centered
#print axioms finite_sector
end Stage46
