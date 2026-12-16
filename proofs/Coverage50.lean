import Labels50
namespace Stage50.Shared.Labels
open Stage47 Stage48.Reduction Stage49.Sampling Stage49.Checksum SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {P n D a N l : ℕ} [NeZero P]

abbrev Record (P : ℕ) := List (Option (Fin P))

def bank (p : Law (Record P)) : ℕ → Law (List (Record P))
  | 0 => Law.certain []
  | k+1 => p.bind (fun t => (bank p k).bind fun ts => Law.certain (t :: ts))

def empty (E : Finset (Record P)) (ts : List (Record P)) :=
  ∀ t ∈ ts, t ∉ E

theorem independent (hd : 0 < D) (ha : a ≤ D) (z : Fin n → Fin P) (I : List (Fin n))
    (E : Finset (Record P)) (N : ℕ) :
    (bank (row a hd z I) N).ev (fun ts => Law.indicator (empty E ts)) =
    (1-eventMass (wholeTables (fun _ : Fin n => filterMenu) I)
      (tableWeight (filterBase ((a:ℝ)/D)) I) E)^N := by
  let p := row a hd z I
  let q := p.ev (fun t => Law.indicator (t ∈ E))
  rw [←hit hd ha z I E]
  change (bank p N).ev _ = (1-q)^N
  induction N with
  | zero => simp [bank,Law.certain,Law.indicator,empty]
  | succ N ih =>
    have step (t : Record P) :
        (bank p N).ev (fun ts => Law.indicator (empty E (t::ts))) =
        (1-Law.indicator (t ∈ E))*(1-q)^N := by
      by_cases h : t ∈ E
      · simp [empty,Law.indicator,h,Law.const]
      have drop (ts : List (Record P)) : empty E (t::ts) = empty E ts := by simp [empty,h]
      simp only [drop,ih]
      simp [Law.indicator,h]
    have strip : p.ev (fun t => 1-Law.indicator (t ∈ E)) = 1-q := by
      apply eq_sub_of_add_eq
      change _ + p.ev _ = _
      rw [← p.add]
      simpa only [sub_add_cancel] using
        (show p.ev (fun t => (1-Law.indicator (t ∈ E))+Law.indicator (t ∈ E)) = 1 by
          simp only [sub_add_cancel,p.const])
    rw [bank]
    simp only [Law.bind,Law.certain,step]
    rw [pow_succ',← strip]
    have scale (f : Record P → ℝ) (r : ℝ) :
        p.ev (fun x => f x*r) = p.ev f*r := by
      unfold p
      rw [push hd ha,push hd ha,sum_mul]
      exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    exact scale _ _

def accepted (I : Finset (Fin n)) (y : Fin n → Pattern) (r : ℝ)
    (H L : Fin n → Option (Fin P) → ℝ) :=
  blockPass (fun _ : Fin n => filterMenu)
    (fun i t => H i t*lambda₂) (fun i t => L i t*lambda₂) I.toList
    ((r*((shape I y).A*lambda₂)-3*(eps*lambda₂))*I.card)
    ((r*((shape I y).E*lambda₂)-3*(eps*lambda₂))*I.card)

/-- Exact independent rows, each from an activation and residue menu.
No bound on the number of overlapping successes is required here. -/
theorem designated (hd : 0 < D) (ha : a ≤ D) (z x : Phase P n)
    (I : Finset (Fin n)) (y : Fin n → Pattern)
    (H L : Fin n → Option (Fin P) → ℝ)
    (len : 13500000000000000000 ≤ I.card) (hl : l ≤ I.card)
    (hD : ∀ i, |(y i).D - (scores (x i)).D| ≤ err)
    (hA : ∀ i, |(y i).A - (scores (x i)).A| ≤ err)
    (hE : ∀ i, |(y i).E - (scores (x i)).E| ≤ err)
    (hH : ∀ i t, |H i t - high x i t/lambda₂| ≤ err)
    (hL : ∀ i t, |L i t - low P n i t/lambda₂| ≤ err)
    (hr : unitWeight (((a:ℝ)/D*(shape I y).D+4*eps)*I.card) ≤ N) :
    (bank (row a hd z I.toList) N).ev (fun ts =>
      Law.indicator (empty (accepted I y ((a:ℝ)/D) H L) ts)) ≤ Grid.miss l := by
  rw [independent hd ha]
  have h := Stage49.Checksum.row x I y ((a:ℝ)/D) H L (by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
    len hD hA hE hH hL
  apply Grid.rows _ h hr hl
  let E := accepted I y ((a:ℝ)/D) H L
  let p := row a hd z I.toList
  change eventMass (wholeTables (fun _ : Fin n => filterMenu) I.toList)
    (tableWeight (filterBase ((a:ℝ)/D)) I.toList) E ≤ 1
  rw [←hit hd ha z _ E]
  apply le_trans _ (p.const 1).le
  apply p.mono
  intro t
  unfold Law.indicator
  split <;> norm_num

#print axioms independent
#print axioms designated
end
end Stage50.Shared.Labels
