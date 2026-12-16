import Rounding
import Matches

/-! The match index set for split frequency digits and finite block
tables. Multiplicity is computable by intersections inside each block. -/
namespace Stage48.Reduction
open Stage47 Finset
noncomputable section
set_option maxHeartbeats 1600000

variable {P H B m n : ℕ}

abbrev MatchIndex (m : ℕ) := (ℕ × ℕ) × (Fin m → ℕ)
abbrev Pass (m : ℕ) := ℕ → Fin m → Finset ℕ

def digits (B : ℕ) (k : Fin P) := (k.val / B,k.val % B)

def keyAt (P B : ℕ) (d : ℕ × ℕ) :=
  if h : B*d.1+d.2 < P then some (⟨_,h⟩ : Fin P) else none

theorem key_digits (k : Fin P) (B : ℕ) : keyAt P B (digits B k) = some k := by
  unfold keyAt digits
  simp [Nat.div_add_mod,k.isLt]

theorem digits_key (k : Fin P) (d : ℕ × ℕ) (hd : d.2 < B)
    (h : keyAt P B d = some k) : d = digits B k := by
  unfold keyAt at h
  split at h
  · have he := congrArg Fin.val (Option.some.inj h)
    simp only [Fin.val_mk] at he
    have hb : 0 < B := Nat.zero_lt_of_lt hd
    rw [digits,← he]
    apply Prod.ext
    · simp only [Nat.add_comm (B*d.1),Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hd,
        zero_add]
    · simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hd]
  · contradiction

def shared (hi lo : Pass m) (d : ℕ × ℕ) (b : Fin m) := hi d.1 b ∩ lo d.2 b

def joined (P H B : ℕ) (hi lo : Pass m) : Matches P (MatchIndex m) where
  indices := ((range H) ×ˢ (range B)).biUnion (fun d =>
    ({d} : Finset (ℕ × ℕ)) ×ˢ Fintype.piFinset (shared hi lo d))
  key := fun x => keyAt P B x.1

theorem mem_joined (P H B : ℕ) (hi lo : Pass m) (x : MatchIndex m) :
    x ∈ (joined P H B hi lo).indices ↔
      (x.1.1 < H ∧ x.1.2 < B) ∧ x.2 ∈ Fintype.piFinset (shared hi lo x.1) := by
  simp only [joined,mem_biUnion,mem_product,mem_range,mem_singleton]
  constructor
  · rintro ⟨d,hd,he,hf⟩
    subst d
    exact ⟨hd,hf⟩
  · rintro ⟨hd,hf⟩
    exact ⟨_,hd,rfl,hf⟩

theorem multiplicity (hi lo : Pass m) (k : Fin P) (hb : 0 < B) (hP : P ≤ H*B) :
    (joined P H B hi lo).mu k = ∏ b, (shared hi lo (digits B k) b).card := by
  rw [Matches.mu,← Fintype.card_piFinset]
  have h1 : (digits B k).1 < H :=
    (Nat.div_lt_iff_lt_mul hb).mpr (k.isLt.trans_le hP)
  have h2 : (digits B k).2 < B := Nat.mod_lt _ hb
  refine card_bij' (fun x _ => x.2) (fun y _ => (digits B k,y)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,he⟩ := mem_filter.mp hx
    obtain ⟨hd,ht⟩ := (mem_joined _ _ _ _ _ _).mp h
    rw [← digits_key k x.1 hd.2 he]
    exact ht
  · intro y hy
    exact mem_filter.mpr ⟨(mem_joined _ _ _ _ _ _).mpr ⟨⟨h1,h2⟩,hy⟩,key_digits k B⟩
  · intro x hx
    obtain ⟨h,he⟩ := mem_filter.mp hx
    have hd := (mem_joined _ _ _ _ _ _).mp h
    exact Prod.ext (digits_key k x.1 hd.1.2 he).symm rfl
  · intros; rfl

theorem covered (hi lo : Pass m) (k : Fin P) (hb : 0 < B) (hP : P ≤ H*B)
    (h : ∀ b, (shared hi lo (digits B k) b).Nonempty) :
    0 < (joined P H B hi lo).mu k := by
  rw [multiplicity _ _ _ hb hP]
  exact prod_pos (fun b _ => card_pos.mpr (h b))

variable [NeZero P]

/-- On an honest assignment with accurate scores, Good follows from just
the count cap and the common-table events (the two probabilistic obligations). -/
theorem good_of_blocks (s : Pattern) (hi lo : Pass m) (eligible : Fin P → Prop)
    (x : Fin P → Phase P n) (t : Fin P → Fin n → Pattern) (j : Fin n → Fin m)
    (hn : 0 < n) (hb : 0 < B) (hP : P ≤ H*B)
    (assign : ∀ k, eligible k → s = pattern j (t k))
    (eval : ∀ k i, |(t k i).D - (scores (x k i)).D| ≤ err ∧
      |(t k i).A - (scores (x k i)).A| ≤ err ∧
      |(t k i).E - (scores (x k i)).E| ≤ err)
    (hcount : (joined P H B hi lo).indices.card ≤ s.limit n)
    (hpass : ∀ k, eligible k → ∀ b, (shared hi lo (digits B k) b).Nonempty) :
    Good s ⟨joined P H B hi lo, eligible, x⟩ := by
  refine ⟨hcount,fun k hk => ⟨?_,covered hi lo k hb hP (hpass k hk)⟩⟩
  rw [assign k hk]
  exact rounded_fit _ _ _ hn (fun i => (eval k i).1)
    (fun i => (eval k i).2.1) (fun i => (eval k i).2.2)

/-- The direct branch requires no moment estimate. -/
theorem direct_cap {M : Type} (s : Pattern) (t : Trial P n M)
    (hs : ¬ s.sampled) (hg : Good s t) :
    (t.labels.indices.card:ℝ) ≤ unitWeight ((τ + 18*eps)*n) := by
  have h : Δ ≤ s.rate*s.U := le_of_not_gt hs
  have h1 : η - s.rate*s.U + 18*eps ≤ τ + 18*eps := by
    unfold Δ at h; linarith
  exact hg.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (by positivity)) lambda_pos.le))

#print axioms multiplicity
#print axioms covered
#print axioms good_of_blocks
#print axioms direct_cap
end
end Stage48.Reduction
