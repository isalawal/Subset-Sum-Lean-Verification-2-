import Law

namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1000000
variable {n b M D H p w t : Nat} {v : Bool} {T : Tree}

/-- Sufficient for the adaptive word error to be at most 1/12.
    Works uniformly in the actual input bit length, including large b. -/
theorem word_room (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hH : H ≤ 2^(n+b)) (hM : M ≤ 2^(2*(n+b))) :
    12*H*M ≤ 2^(wordLength n b) := by
  calc
    12*H*M ≤ 2^4 * 2^(n+b) * 2^(2*(n+b)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) hH) hM
    _ = 2^(4+(n+b)+2*(n+b)) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold wordLength; omega)

theorem dyadic_draw {L : Nat} (hL : L ≤ w) : 2^w % 2^L = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ hL)

theorem Law.two_thirds (h : Law (2^w) M D v T H p)
    (ht : H ≤ t) (hD : 0 < D) (hgood : 3*D ≤ 4*p) (hcap : 12*H*M ≤ 2^w) :
    2 * 2^(w*t) ≤ 3 * hits w t v T := by
  rw [Nat.pow_mul]
  have h₁ := Nat.mul_le_mul_left (2^w*(2^w)^t) hgood
  have h₂ := Nat.mul_le_mul_left 12 (h.lower ht)
  have h₃ := Nat.mul_le_mul_right (D*(2^w)^t) hcap
  have h₄ : 3*(D*2^w*(2^w)^t) ≤ 4*(2^w*(2^w)^t*p) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁ (Nat.le_of_eq (by ac_rfl)))
  rw [Nat.mul_add] at h₂
  have h₅ : 12*(H*M*D*(2^w)^t) ≤ D*2^w*(2^w)^t := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ (Nat.le_of_eq (by ac_rfl)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hD (Nat.pow_pos (by decide : 0 < 2) (n := w)))
  rw [show D*2^w*(2*(2^w)^t) = 2*(D*2^w*(2^w)^t) by ac_rfl,
    show D*2^w*(3*hits w t v T) = 3*(D*2^w*hits w t v T) by ac_rfl]
  omega

theorem run_hits (P : List Instr) (x : Instance n) (T : Tree) (t : Nat)
    (hRun : ∀ ρ, run P x ρ t = some (T.read ρ)) (v : Bool) :
    count (fun s => run P x (tape _ s) t = some v) (2^(wordLength n x.bits*t)) =
      hits (wordLength n x.bits) t v T := by
  rw [hits,official_count,official_count]
  apply totals
  intro i _
  simp only [hRun, Option.some.injEq]

/-- The only program-specific obligation is to implement the modeled tree
    on every tape. The ideal lower bound includes all modeled failure leaves. -/
theorem correct (P : List Instr) (x : Instance n) (T : Tree) (t : Nat)
    (hRun : ∀ ρ, run P x ρ t = some (T.read ρ))
    (v : Bool) (hv : v = true ↔ x.yes)
    (ht : H ≤ t) (hD : 0 < D)
    (hLaw : Law (2^wordLength n x.bits) M D v T H p)
    (hgood : 3*D ≤ 4*p) (hcap : 12*H*M ≤ 2^wordLength n x.bits) :
    Correct P x := by
  have hh := hLaw.two_thirds ht hD hgood hcap
  rw [← run_hits P x T t hRun v] at hh
  refine ⟨t,fun ρ => by rw [hRun]; rfl, ?_⟩
  cases v
  · exact .inr ⟨fun hx => Bool.false_ne_true (hv.mpr hx), hh⟩
  · exact .inl ⟨hv.mp rfl,hh⟩

/-- Direct form with only a finite operational budget and ideal good fraction.
    H may be much smaller than the instruction horizon t. -/
theorem correct_bounded (P : List Instr) (x : Instance n) (T : Tree) (t : Nat)
    (hRun : ∀ ρ, run P x ρ t = some (T.read ρ))
    (v : Bool) (hv : v = true ↔ x.yes) (hn : 2 ≤ n) (ht : H ≤ t)
    (hH : H ≤ 2^(n+x.bits)) (hM : M ≤ 2^(2*(n+x.bits)))
    {K : Nat} (hTree : Budget (2^wordLength n x.bits) M K T H)
    (hgood : 3 * mult K ^ H ≤ 4 * ideal (mult K) v T H) :
    Correct P x := by
  exact correct P x T t hRun v hv ht (Nat.pow_pos (mult_pos _)) (hTree.ideal_law v)
    hgood (word_room hn (by unfold Instance.bits; omega) hH hM)

#print axioms word_room
#print axioms dyadic_draw
#print axioms Law.two_thirds
#print axioms run_hits
#print axioms correct
#print axioms correct_bounded
end Stage48.Randomness
