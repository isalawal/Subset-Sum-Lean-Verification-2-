import Stage49.reduction.Frozen
/-! Read an isolated indexed witness directly from perturbed Fourier residuals.
No greedy suffix decisions or independence among probes are required. -/
namespace Stage49.Probe
open scoped Fin.NatCast
open Stage48.Reduction Stage49.Sampling Finset
noncomputable section
set_option maxHeartbeats 3000000
variable {P n B J : ℕ} [NeZero P] {M : Type}

def turn (P : ℕ) [NeZero P] : Fin P := ⟨P/2,by have := NeZero.pos P; omega⟩

theorem separation (hP : 2 ≤ P) : 1 ≤ ‖char (turn P)-1‖ := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have lo : (P:ℝ) ≤ 4*(↑(P/2 : ℕ):ℝ) := by exact_mod_cast (by omega : P ≤ 4*(P/2))
  have hi : 2*(↑(P/2 : ℕ):ℝ) ≤ P := by exact_mod_cast (by omega : 2*(P/2) ≤ P)
  have re : (char (turn P)).re ≤ 0 := by
    rw [char,Complex.exp_ofReal_mul_I_re]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · change Real.pi / 2 ≤ 2 * Real.pi * (↑(P/2 : ℕ):ℝ) / P
      rw [le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le]
    · change 2 * Real.pi * (↑(P/2 : ℕ):ℝ) / P ≤ _
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,mul_pos Real.pi_pos hp]
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,Complex.one_re,abs_of_nonpos (by linarith)]
  linarith

def offset (P : ℕ) [NeZero P] (i : Option (Fin n)) : Phase P n :=
  fun j => if i = some j then turn P else 0

def probe (x : Phase P n) (i : Option (Fin n)) := x + offset P i

theorem uniform (i : Option (Fin n)) (f : Phase P n → ℝ) :
    (∑ x, f (probe x i)) = ∑ x, f x := by
  apply Fintype.sum_equiv (Equiv.addRight (offset P i))
  intro x; rfl

theorem change (x : Phase P n) (i : Fin n) (S : Finset (Fin n)) :
    phase (probe x (some i)) S =
      phase x S * (if i ∈ S then char (turn P) else 1) := by
  have e : (∑ j ∈ S, offset P (some i) j) = if i ∈ S then turn P else 0 := by
    simp [offset,eq_comm]
  rw [phase,phase,probe]
  simp only [Pi.add_apply,sum_add_distrib,e,char_add]
  split <;> simp [char_zero]

def decode (d : Option (Fin n) → ℂ) : Finset (Fin n) :=
  univ.filter fun i => 1/2 ≤ ‖d (some i)-d none‖

theorem robust (hP : 2 ≤ P) (x : Phase P n) (S : Finset (Fin n)) (d : Option (Fin n) → ℂ)
    (h : ∀ i, ‖d i - phase (probe x i) S‖ ≤ 3/16) : decode d = S := by
  ext i
  rw [decode,mem_filter,and_iff_right (mem_univ i)]
  have e₀ : probe x none = x := by ext; simp [probe,offset]
  have h₀ := h none
  rw [e₀] at h₀
  have h₁ := h (some i)
  rw [change] at h₁
  by_cases hi : i ∈ S
  · rw [if_pos hi] at h₁
    refine iff_of_true ?_ hi
    have b : 1 ≤ ‖phase x S * char (turn P) - phase x S‖ := by
      rw [←mul_sub_one,norm_mul,phase,norm_char,one_mul]
      exact separation hP
    have h₂ := abs_norm_sub_norm_le (d (some i)-d none) (phase x S * char (turn P) - phase x S)
    rw [show d (some i) - d none - (phase x S * char (turn P) - phase x S) =
      d (some i) - phase x S * char (turn P) - (d none - phase x S) by ring] at h₂
    have h₃ := h₂.trans (norm_sub_le _ _)
    linarith only [b,h₀,h₁,(abs_le.mp h₃).1]
  · rw [if_neg hi,mul_one] at h₁
    refine iff_of_false ?_ hi
    rw [show d (some i) - d none = (d (some i)-phase x S)-(d none-phase x S) by ring]
    exact not_le.mpr ((norm_sub_le _ _).trans_lt (by linarith only [h₀,h₁]))

theorem accuracy {c : Fin n → ℕ} {x : Phase P n} {s : Fin J → Pattern}
    {a : Fin J → Trial P n M} (h : Honest c x s a) (t : Fin B → ℕ)
    (hJ : 0 < J) (v : Fin J → Fin B → ℂ)
    (hv : ¬ deviations s a (fun i => (t i:Fin P)) v) (i : Fin B) (V A : ℂ)
    (hV : ‖V - ∑ j, v j i‖ ≤ 1/16) (hA : ‖A - aliases c x (t i)‖ ≤ 1/16) :
    ‖V - A - truth c x (t i)‖ ≤ 3/16 := by
  have he := checksums h t hJ v hv i
  rw [←cancel,show V-A-(fourier c x (t i)-aliases c x (t i)) =
    ((V-∑ j, v j i)+((∑ j, v j i)-fourier c x (t i)))-(A-aliases c x (t i)) by ring]
  have aux := norm_add_le (V-∑ j, v j i) ((∑ j, v j i)-fourier c x (t i))
  exact (norm_sub_le _ _).trans (by linarith only [hV,hA,he,aux])

/-- Decode all polynomially many targets and check original weights.
Soundness needs no error or isolation assumption on a NO input. -/
theorem witness (hP : 2 ≤ P) (c : Fin n → ℕ) (u : Fin n → Fin B) (x : Phase P n) (t : ℕ)
    (d : Fin (radix n B) → Option (Fin n) → ℂ)
    (hi : Yes c t → Isolated c u t)
    (ok : Yes c t → ∀ j i, ‖d j i - truth (encode c u) (probe x i) (target t j)‖ ≤ 3/16) :
    (∃ j, weight c (decode (d j)) = t) ↔ Yes c t := by
  constructor
  · rintro ⟨j,hj⟩; exact ⟨_,hj⟩
  intro hy
  obtain ⟨S,hs,unique⟩ := hi hy
  let j : Fin (radix n B) := ⟨_,cost_lt u S⟩
  have he (i) : truth (encode c u) (probe x i) (target t j) = phase (probe x i) S := by
    rw [truth,sum_eq_single_of_mem S (mem_powerset.mpr (subset_univ S)),
      if_pos ((encoded _ _ _ j _).mpr ⟨hs,rfl⟩)]
    intro R _ hr
    apply if_neg
    intro h
    obtain ⟨h₁,h₂⟩ := (encoded _ _ _ _ _).mp h
    exact hr (unique R h₁ h₂.le)
  refine ⟨j,?_⟩
  rw [robust hP x S (d j) (fun i => by rw [←he]; exact ok hy j i)]
  exact hs

#print axioms separation
#print axioms uniform
#print axioms change
#print axioms robust
#print axioms accuracy
#print axioms witness
end
end Stage49.Probe
