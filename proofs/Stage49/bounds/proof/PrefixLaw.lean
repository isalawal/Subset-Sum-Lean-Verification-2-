import Submission.ExecutionBridge

/-! Uniform prefix states. Even when the prefix is part of a randomized
program, an unchanged cursor implies the very same trace endpoint on every tape. -/
namespace Stage49.Bounds
open BigOSpeedrun.SubsetSum SpeedrunDraft

private theorem tick_window {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (s t : Config w) (h : tick P ρ s = .running t) :
    s.r ≤ t.r ∧ t.r ≤ s.r+1 ∧
    ∀ σ, (∀ j, s.r ≤ j → j < t.r → ρ j = σ j) → tick P σ s = .running t := by
  cases hi : P.getD s.pc .reject <;> simp only [tick,hi] at h
  all_goals try contradiction
  all_goals cases h
  all_goals refine ⟨by simp, by simp, ?_⟩
  all_goals intro σ he
  all_goals simp only [tick,hi]
  rw [he s.r (Nat.le_refl _) (Nat.lt_succ_self _)]

/-- Traces that are still running only depend on the words already consumed,
even if the program may inspect additional words starting from its current PC. -/
theorem drive_window {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (k : Nat) (s u : Config w) (h : drive P ρ k s = .running u) :
    s.r ≤ u.r ∧ u.r ≤ s.r+k ∧
    ∀ σ, (∀ j, s.r ≤ j → j < u.r → ρ j = σ j) → drive P σ k s = .running u := by
  induction k generalizing s with
  | zero =>
    rw [drive] at h
    cases h
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩
  | succ k ih =>
    rw [drive] at h
    cases ht : tick P ρ s with
    | halted v => rw [ht] at h; contradiction
    | running t =>
      rw [ht] at h
      obtain ⟨ha,hb,hc⟩ := tick_window P ρ s t ht
      obtain ⟨hd,he,hf⟩ := ih t h
      refine ⟨by omega,by omega,?_⟩
      intro σ eq
      rw [drive,hc σ (fun j hj hl => eq j hj (by omega))]
      exact hf σ (fun j hj hl => eq j (by omega) hl)

theorem zero_draw_drive {w : Nat} (P : List Instr) (ρ σ : Nat → BitVec w)
    (k : Nat) (s u : Config w) (h : drive P ρ k s = .running u) (h0 : u.r = s.r) :
    drive P σ k s = .running u :=
  (drive_window P ρ k s u h).2.2 σ (by intro j hj hl; omega)

#print axioms drive_window
#print axioms zero_draw_drive
end Stage49.Bounds
