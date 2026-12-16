import Submission.MergeMath

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

/-- Absolute positions make the two halves restrictions of one Boolean mask. -/
def picked (f : Nat → Nat) (o : Nat) (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => picked f o S k + if S (o+k) then f (o+k) else 0

/-- Number of index subsets, with distinct choices even for equal weights. -/
def ways (f : Nat → Nat) (o : Nat) : Nat → Nat → Nat
  | 0, v => if 0 = v then 1 else 0
  | k+1, v => ways f o k v +
      if f (o+k) ≤ v then ways f o k (v - f (o+k)) else 0

private theorem picked_congr (f : Nat → Nat) (o k : Nat) (S T : Nat → Bool)
    (h : ∀ i, o ≤ i → i < o+k → S i = T i) : picked f o S k = picked f o T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [picked, picked, ih (fun i hl hu => h i hl (by omega)), h (o+k) (by omega) (by omega)]

theorem ways_support (f : Nat → Nat) (o k v : Nat) :
    0 < ways f o k v ↔ ∃ S, picked f o S k = v := by
  induction k generalizing v with
  | zero =>
    simp [ways, picked, eq_comm]; split <;> simp_all
  | succ k ih =>
    rw [ways, Nat.add_pos_iff_pos_or_pos, ih]
    have extend (S : Nat → Bool) (b : Bool) :
        picked f o (fun i => if i = o+k then b else S i) (k+1) =
          picked f o S k + if b then f (o+k) else 0 := by
      rw [picked, picked_congr f o k _ S (fun i _ hu => ite_eq_right (by omega)), ite_eq_left rfl]
    constructor
    · rintro (⟨S,h⟩ | h)
      · exact ⟨_, (extend S false).trans h⟩
      · split at h
        · obtain ⟨S,hS⟩ := (ih _).mp h
          refine ⟨_, (extend S true).trans ?_⟩
          simp only [ite_true]; omega
        · omega
    · rintro ⟨S,h⟩
      rw [picked] at h
      split at h
      · right
        rw [ite_eq_left (by omega), ih]
        exact ⟨S, by omega⟩
      · exact Or.inl ⟨S,by omega⟩

private theorem count_shift (a : Nat → Nat) (s d v : Nat) :
    mergeCount (fun i => a i + d) v s =
      if d ≤ v then mergeCount a (v-d) s else 0 := by
  induction s with
  | zero => simp [mergeCount]
  | succ s ih =>
    rw [mergeCount, ih]
    split
    · rw [mergeCount]; split <;> split <;> omega
    · rw [ite_eq_right (by omega)]

structure HalfSums (f : Nat → Nat) (o k : Nat) (a : Nat → Nat) : Prop where
  sorted : MergeSorted a (2^k)
  counts : ∀ v, mergeCount a v (2^k) = ways f o k v

theorem half_zero (f : Nat → Nat) (o : Nat) : HalfSums f o 0 (fun _ => 0) := by
  exact ⟨fun _ _ _ _ => Nat.le_refl _, fun v => by simp [ways, mergeCount]⟩

theorem half_next {f a b : Nat → Nat} {o k : Nat} (h : HalfSums f o k a)
    (hs : MergeSorted b (2*2^k))
    (hc : ∀ v, mergeCount b v (2*2^k) =
      mergeCount a v (2^k) + mergeCount (fun i => a i + f (o+k)) v (2^k)) :
    HalfSums f o (k+1) b := by
  constructor
  · rw [Nat.pow_succ, Nat.mul_comm]; exact hs
  · intro v
    rw [Nat.pow_succ, Nat.mul_comm, hc, count_shift, h.counts, h.counts, ways]

theorem half_support {f a : Nat → Nat} {o k : Nat} (h : HalfSums f o k a) (v : Nat) :
    (∃ i, i < 2^k ∧ a i = v) ↔ ∃ S, picked f o S k = v := by
  rw [← merge_count_pos_iff, h.counts, ways_support]

theorem half_bound {f a : Nat → Nat} {o k D : Nat} (h : HalfSums f o k a)
    (hf : ∀ i, f i ≤ D) (i : Nat) (hi : i < 2^k) : a i ≤ k*D := by
  obtain ⟨S,hs⟩ := (half_support h (a i)).mp ⟨i,hi,rfl⟩
  rw [← hs]
  clear hs h hi
  induction k with
  | zero => simp [picked]
  | succ k ih =>
    rw [picked, Nat.succ_mul]
    have := hf (o+k)
    split <;> omega

def weight {n : Nat} (x : Instance n) (i : Nat) : Nat :=
  if h : i < n then x.a ⟨i,h⟩ else 0

private theorem picked_sum (f : Nat → Nat) (S : Nat → Bool) (n : Nat) :
    picked f 0 S n = (List.ofFn fun i : Fin n => if S i.val then f i.val else 0).sum := by
  induction n with
  | zero => simp [picked]
  | succ n ih =>
    rw [picked, ih, List.ofFn_succ_last, List.sum_append, List.sum_singleton, Nat.zero_add]
    rfl

private theorem yes_picked {n : Nat} (x : Instance n) :
    x.yes ↔ ∃ S, picked (weight x) 0 S n = x.t := by
  unfold Instance.yes
  constructor
  · rintro ⟨S,h⟩
    refine ⟨fun i => if hi : i < n then S ⟨i,hi⟩ else false, ?_⟩
    simpa [picked_sum, weight] using h
  · rintro ⟨S,h⟩
    exact ⟨fun i => S i.val, by simpa [picked_sum, weight] using h⟩

private theorem picked_split (f : Nat → Nat) (S : Nat → Bool) (l r : Nat) :
    picked f 0 S (l+r) = picked f 0 S l + picked f l S r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, picked, ih, picked, Nat.zero_add, Nat.add_assoc]

theorem half_pair {n l r : Nat} (x : Instance n) (hlr : l+r = n)
    {a b : Nat → Nat} (ha : HalfSums (weight x) 0 l a) (hb : HalfSums (weight x) l r b) :
    x.yes ↔ ∃ u v, u < 2^l ∧ v < 2^r ∧ a u + b v = x.t := by
  rw [yes_picked]
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨u,hu,eu⟩ := (half_support ha _).mpr ⟨S,rfl⟩
    obtain ⟨v,hv,ev⟩ := (half_support hb _).mpr ⟨S,rfl⟩
    exact ⟨u,v,hu,hv,by rw [eu, ev, ← picked_split, hlr, h]⟩
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨S,hs⟩ := (half_support ha _).mp ⟨u,hu,rfl⟩
    obtain ⟨T,ht⟩ := (half_support hb _).mp ⟨v,hv,rfl⟩
    let U := fun i => if i < l then S i else T i
    have hj := picked_split (weight x) U l r
    rw [hlr, picked_congr _ 0 l U S (fun _ _ hi => ite_eq_left (by omega)),
        picked_congr _ l r U T (fun _ hi _ => ite_eq_right (by omega)), hs, ht, h] at hj
    exact ⟨U,hj⟩

#print axioms ways_support
#print axioms half_zero
#print axioms half_next
#print axioms half_support
#print axioms half_bound
#print axioms half_pair
end SpeedrunDraft
