import Fourier

/-! Indexed isolation reduction. Error bounds are required simultaneously
for all s in Fin (1+n*B). No assumption of distinct weights or nonzero
target is made. -/

namespace Stage48.Reduction
open Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {P n B : ℕ}

def cost (u : Fin n → Fin B) (S : Finset (Fin n)) :=
  ∑ i ∈ S, ((u i).val + 1)
def radix (n B : ℕ) := n*B + 1
def encode (c : Fin n → ℕ) (u : Fin n → Fin B) :=
  fun i => radix n B * c i + ((u i).val + 1)
def target (t : ℕ) (s : Fin (radix n B)) := radix n B * t + s.val

theorem cost_lt (u : Fin n → Fin B) (S : Finset (Fin n)) :
    cost u S < radix n B := by
  apply Nat.lt_succ_of_le
  have h := sum_le_card_nsmul S (fun i => (u i).val + 1) B (fun i _ => (u i).isLt)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right B ((card_le_univ _).trans_eq (Fintype.card_fin _)))

theorem encoded (c : Fin n → ℕ) (u : Fin n → Fin B)
    (t : ℕ) (s : Fin (radix n B)) (S : Finset (Fin n)) :
    weight (encode c u) S = target t s ↔ weight c S = t ∧ cost u S = s.val := by
  have hr : 0 < radix n B := Nat.succ_pos _
  have expand : weight (encode c u) S = radix n B * weight c S + cost u S := by
    simp only [weight,encode,cost,sum_add_distrib,← mul_sum]
  rw [expand,target]
  constructor
  · intro h
    have he := congrArg (fun x => x / radix n B) h
    dsimp only at he
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (cost_lt u S),
      Nat.add_comm (radix n B * t),Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt s.isLt,zero_add,zero_add] at he
    rw [he] at h
    exact ⟨he,Nat.add_left_cancel h⟩
  · rintro ⟨h,g⟩
    rw [h,g]

def Yes (c : Fin n → ℕ) (t : ℕ) := ∃ S, weight c S = t

theorem transformed (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ) :
    Yes c t ↔ ∃ s : Fin (radix n B), Yes (encode c u) (target t s) := by
  constructor
  · rintro ⟨S,h⟩
    exact ⟨⟨_,cost_lt u S⟩,S,(encoded _ _ _ _ _).mpr ⟨h,rfl⟩⟩
  · rintro ⟨s,S,h⟩
    exact ⟨S,((encoded _ _ _ _ _).mp h).1⟩

/-- A unique minimum of the tie cost suffices. -/
def Isolated (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ) :=
  ∃ S, weight c S = t ∧ ∀ T, weight c T = t → cost u T ≤ cost u S → T = S

variable [NeZero P]

theorem no_signal (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) (h : ¬ Yes c t) :
    truth c x t = 0 := by
  exact sum_eq_zero (fun S _ => if_neg (fun he => h ⟨S,he⟩))

theorem unit_signal (c : Fin n → ℕ) (u : Fin n → Fin B) (x : Phase P n)
    (t : ℕ) (h : Isolated c u t) :
    ∃ s : Fin (radix n B), ‖truth (encode c u) x (target t s)‖ = 1 := by
  obtain ⟨S,hw,hu⟩ := h
  let s : Fin (radix n B) := ⟨_,cost_lt u S⟩
  refine ⟨s,?_⟩
  rw [truth,sum_eq_single_of_mem S (mem_powerset.mpr (subset_univ S)),
    if_pos ((encoded _ _ _ s _).mpr ⟨hw,rfl⟩),phase,norm_char]
  intro T _ hn
  apply if_neg
  intro h
  obtain ⟨hw',hc⟩ := (encoded _ _ _ _ _).mp h
  exact hn (hu T hw' hc.le)

theorem residual (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) (V A : ℂ)
    (hv : ‖V - fourier c x t‖ ≤ 1/8) (ha : ‖A - aliases c x t‖ ≤ 1/16) :
    |‖V - A‖ - ‖truth c x t‖| ≤ 3/16 := by
  rw [← cancel]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show V - A - (fourier c x t - aliases c x t) =
    (V-fourier c x t)-(A-aliases c x t) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

/-- On NO, no isolation premise is needed. On YES this applies to the
unique-minimum event. The estimates need not be independent across s. -/
theorem decision (c : Fin n → ℕ) (u : Fin n → Fin B) (x : Phase P n) (t : ℕ)
    (V A : Fin (radix n B) → ℂ)
    (hv : ∀ s, ‖V s - fourier (encode c u) x (target t s)‖ ≤ 1/8)
    (ha : ∀ s, ‖A s - aliases (encode c u) x (target t s)‖ ≤ 1/16)
    (hi : Yes c t → Isolated c u t) :
    (∃ s, 1/2 ≤ ‖V s - A s‖) ↔ Yes c t := by
  have h (s) := residual _ _ _ _ _ (hv s) (ha s)
  constructor
  · rintro ⟨s,hs⟩
    by_contra hn
    have hn' : ¬ Yes (encode c u) (target t s) :=
      fun he => hn ((transformed c u t).mpr ⟨s,he⟩)
    have he := (abs_le.mp (h s)).2
    rw [no_signal _ _ _ hn',norm_zero] at he
    linarith
  · intro hy
    obtain ⟨s,hs⟩ := unit_signal _ _ x _ (hi hy)
    refine ⟨s,?_⟩
    have he := (abs_le.mp (h s)).1
    rw [hs] at he
    linarith

#print axioms encoded
#print axioms transformed
#print axioms unit_signal
#print axioms decision
end
end Stage48.Reduction
