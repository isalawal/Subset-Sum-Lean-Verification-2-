import DirectMerge51

/-! Actual selected-item control and setup/advance boundaries of the
    existing directBuildPrefix. No change to its instruction list. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

/-- All PCs refer to DirectBuild51. An exhausted item iterator goes
    directly to the side-completion code. -/
theorem direct_items_done (e : DirectBuildAt P p) (r : Nat)
    (h : ¬m 25 < m 17) (un : m 83 < m 82) :
    Traced P ρ ⟨p+21,r,m⟩ 2 ⟨p+80,r,m⟩ := by
  have a := branch (a:=25) (b:=17) (i:=p+23) (beginTrace P ρ (p+21) r m) (e 21 (by decide)) (by decide) (by decide)
  rw [ite_eq_right h] at a
  have b := branch (a:=83) (b:=82) (i:=p+80) a (e 22 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at b
  exact b

/-- Exact tail classification. No flag read occurs on either tail. -/
theorem direct_tail_select (e : DirectBuildAt P p) (r : Nat)
    (h : m 25 < m 17) (core : ¬m 25 < m 18) (un : m 83 < m 82) :
    ∃ t≤5, Traced P ρ ⟨p+21,r,m⟩ t
      ⟨if (if m 25 < m 19 then m 24 < m 82 else m 83 < m 24)
        then p+34 else p+76,r,m⟩ := by
  have a := branch (a:=25) (b:=17) (i:=p+23) (beginTrace P ρ (p+21) r m) (e 21 (by decide)) (by decide) (by decide)
  rw [ite_eq_left h] at a
  have b := branch (a:=25) (b:=18) (i:=p+29) a (e 23 (by decide)) (by decide) (by decide)
  rw [ite_eq_right core] at b
  have c := branch (a:=25) (b:=19) (i:=p+27) b (e 24 (by decide)) (by decide) (by decide)
  by_cases left : m 25 < m 19
  · rw [ite_eq_left left] at c
    simp only [left, if_true]
    have d := branch (a:=24) (b:=82) (i:=p+34) c (e 27 (by decide)) (by decide) (by decide)
    by_cases take : m 24 < m 82
    · rw [ite_eq_left take] at d ⊢
      exact ⟨4,by decide,d⟩
    · rw [ite_eq_right take] at d ⊢
      have f := branch (a:=83) (b:=82) (i:=p+76) d (e 28 (by decide)) (by decide) (by decide)
      rw [ite_eq_left un] at f
      exact ⟨5,by decide,f⟩
  · rw [ite_eq_right left] at c
    simp only [left, if_false]
    have d := branch (a:=83) (b:=24) (i:=p+34) c (e 25 (by decide)) (by decide) (by decide)
    by_cases take : m 83 < m 24
    · rw [ite_eq_left take] at d ⊢
      exact ⟨4,by decide,d⟩
    · rw [ite_eq_right take] at d ⊢
      have f := branch (a:=83) (b:=82) (i:=p+76) d (e 26 (by decide)) (by decide) (by decide)
      rw [ite_eq_left un] at f
      exact ⟨5,by decide,f⟩

/-- Exact core classification. The loaded flag is compared with the
    current side; the item belongs to this side iff they differ. -/
theorem direct_core_select (e : DirectBuildAt P p) (r : Nat)
    (h : m 25 < m 17) (core : m 25 < m 18)
    (safe : 128 ≤ (m 28+m 25).toNat) (un : m 83 < m 82) :
    ∃ t≤7, ∃ u, Traced P ρ ⟨p+21,r,m⟩ t
      ⟨if m ((m 28+m 25).toNat) ≠ m 24 then p+34 else p+76,r,u⟩ ∧
      (∀ k, k≠34 → k≠35 → u k=m k) := by
  have a := branch (a:=25) (b:=17) (i:=p+23) (beginTrace P ρ (p+21) r m) (e 21 (by decide)) (by decide) (by decide)
  rw [ite_eq_left h] at a
  have b := branch (a:=25) (b:=18) (i:=p+29) a (e 23 (by decide)) (by decide) (by decide)
  rw [ite_eq_left core] at b
  have c := add (i:=34) (a:=28) (b:=25) b (e 29 (by decide)) rfl (by decide) (by decide)
  let v := wr m 34 (m 28+m 25)
  have c' : Traced P ρ ⟨p+21,r,m⟩ 3 ⟨p+30,r,v⟩ := c
  have d := load (i:=35) (a:=34) c' (e 30 (by decide)) rfl (by decide)
    (show (m 28+m 25).toNat≠8 by omega)
  let flag := m ((m 28+m 25).toNat)
  let u := wr v 35 flag
  have d' : Traced P ρ ⟨p+21,r,m⟩ 4 ⟨p+31,r,u⟩ := by
    change Traced P ρ ⟨p+21,r,m⟩ 4 ⟨p+31,r,wr v 35 (v (m 28+m 25).toNat)⟩ at d
    rw [show v (m 28+m 25).toNat=m (m 28+m 25).toNat by
      simp only [v,wr,if_neg (show (m 28+m 25).toNat≠34 by omega)]] at d
    exact d
  have fr (k : Nat) (ha : k≠34) (hb : k≠35) : u k=m k := by
    simp [u,v,wr,ha,hb]
  have uf : u 35 = flag := by simp [u,wr]
  have uc : u 24 = m 24 := fr _ (by decide) (by decide)
  have f := branch (a:=24) (b:=35) (i:=p+34) d' (e 31 (by decide)) (by decide) (by decide)
  rw [uc,uf] at f
  by_cases lo : m 24 < flag
  · have hn : flag ≠ m 24 := by intro eq; rw [eq,BitVec.lt_def] at lo; omega
    rw [ite_eq_left lo] at f
    exact ⟨5,by decide,u,by simpa only [flag,ite_eq_left hn] using f,fr⟩
  · rw [ite_eq_right lo] at f
    have g := branch (a:=35) (b:=24) (i:=p+34) f (e 32 (by decide)) (by decide) (by decide)
    rw [uc,uf] at g
    by_cases hi : flag < m 24
    · have hn : flag ≠ m 24 := by intro eq; rw [eq,BitVec.lt_def] at hi; omega
      rw [ite_eq_left hi] at g
      exact ⟨6,by decide,u,by simpa only [flag,ite_eq_left hn] using g,fr⟩
    · have eq : flag=m 24 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.lt_def] at lo hi
        omega
      rw [ite_eq_right hi] at g
      have a := branch (a:=83) (b:=82) (i:=p+76) g (e 33 (by decide)) (by decide) (by decide)
      have un' : u 83 < u 82 := by rw [fr 83 (by decide) (by decide),fr 82 (by decide) (by decide)]; exact un
      rw [ite_eq_left un'] at a
      exact ⟨7,by decide,u,by simpa only [flag,eq,ne_self_iff_false,↓reduceIte] using a,fr⟩

/-- Exact actual register initialization at the selected-item boundary.
    The old arrays and original weight/flag stream are unchanged. -/
theorem direct_prepare_selected (e : DirectBuildAt P p) (r : Nat)
    (safe : 128 ≤ (m 27).toNat) (zero : m 83 = 0) :
    ∃ u, Traced P ρ ⟨p+34,r,m⟩ 9 ⟨p+43,r,u⟩ ∧
      u 105=m 29 ∧ u 106=m 29 ∧ u 107=m 29+m 31 ∧
      u 108=m 30 ∧ u 109=m (m 27).toNat ∧ u 110=m 26 ∧
      u 111=m 21 ∧ u 117=m 30+m 21 ∧
      (∀ k, k≠33 → (k<105 ∨ 111<k) → k≠117 → u k=m k) := by
  have a := load (i:=33) (a:=27) (beginTrace P ρ (p+34) r m) (e 34 (by decide)) rfl (by decide) (by omega)
  have b := add (i:=105) (a:=29) (b:=83) a (e 35 (by decide)) rfl (by decide) (by decide)
  have c := add (i:=106) (a:=29) (b:=83) b (e 36 (by decide)) rfl (by decide) (by decide)
  have d := add (i:=107) (a:=29) (b:=31) c (e 37 (by decide)) rfl (by decide) (by decide)
  have f := add (i:=108) (a:=30) (b:=83) d (e 38 (by decide)) rfl (by decide) (by decide)
  have g := add (i:=109) (a:=33) (b:=83) f (e 39 (by decide)) rfl (by decide) (by decide)
  have h := add (i:=110) (a:=26) (b:=83) g (e 40 (by decide)) rfl (by decide) (by decide)
  have i := add (i:=111) (a:=21) (b:=83) h (e 41 (by decide)) rfl (by decide) (by decide)
  have j := add (i:=117) (a:=30) (b:=21) i (e 42 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,j,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro k h1 h2 h3
  simp only [wr,ite_eq_right h1,ite_eq_right h3,
    ite_eq_right (by omega : k≠105),ite_eq_right (by omega : k≠106),
    ite_eq_right (by omega : k≠107),ite_eq_right (by omega : k≠108),
    ite_eq_right (by omega : k≠109),ite_eq_right (by omega : k≠110),
    ite_eq_right (by omega : k≠111)]

/-- After the actual merge, read the emitted count and swap the banks. -/
theorem direct_swap (e : DirectBuildAt P p) (r : Nat) (zero : m 83 = 0) :
    ∃ u, Traced P ρ ⟨p+72,r,m⟩ 4 ⟨p+76,r,u⟩ ∧
      u 31=m 108-m 30 ∧ u 29=m 30 ∧ u 30=m 29 ∧
      (∀ k, k≠31 → k≠29 → k≠30 → k≠34 → u k=m k) := by
  have a := sub (i:=31) (a:=108) (b:=30) (beginTrace P ρ (p+72) r m) (e 72 (by decide)) rfl (by decide) (by decide)
  have b := add (i:=34) (a:=29) (b:=83) a (e 73 (by decide)) rfl (by decide) (by decide)
  have c := add (i:=29) (a:=30) (b:=83) b (e 74 (by decide)) rfl (by decide) (by decide)
  have d := add (i:=30) (a:=34) (b:=83) c (e 75 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,d,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro k h1 h2 h3 h4
  simp [wr,h1,h2,h3,h4]

/-- Every item, selected or skipped, advances the same original-index
    pointer and marker.  This is the exact back edge of the outer loop. -/
theorem direct_advance_item (e : DirectBuildAt P p) (r : Nat) (un : m 83 < m 82) :
    ∃ u, Traced P ρ ⟨p+76,r,m⟩ 4 ⟨p+21,r,u⟩ ∧
      u 25=m 25+m 82 ∧ u 26=(m 26 <<< m 82) ∧ u 27=m 27+m 82 ∧
      (∀ k, k≠25 → k≠26 → k≠27 → u k=m k) := by
  have a := add (i:=25) (a:=25) (b:=82) (beginTrace P ρ (p+76) r m) (e 76 (by decide)) rfl (by decide) (by decide)
  have b := alloc_shl (i:=26) (a:=26) (b:=82) a (e 77 (by decide)) rfl (by decide) (by decide)
  have c := add (i:=27) (a:=27) (b:=82) b (e 78 (by decide)) rfl (by decide) (by decide)
  have d := branch (a:=83) (b:=82) (i:=p+21) c (e 79 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨p+76,r,m⟩ 4 ⟨if m 83 < m 82 then p+21 else p+80,r,
    wr (wr (wr m 25 (m 25+m 82)) 26 (m 26 <<< m 82)) 27 (m 27+m 82)⟩ at d
  rw [ite_eq_left un] at d
  refine ⟨_,d,?_,?_,?_,?_⟩ <;> try simp [wr]
  intro k h1 h2 h3
  simp [wr,h1,h2,h3]

#print axioms direct_items_done
#print axioms direct_tail_select
#print axioms direct_core_select
#print axioms direct_prepare_selected
#print axioms direct_swap
#print axioms direct_advance_item

/-- The logical support remaining in either physical merge stream. -/
def mergeSuffix (f : Nat → Nat) (L i v : Nat) : Prop :=
  ∃ a, i≤a ∧ a<L ∧ v=f a

def mergeKeyUnion (f : Nat → Nat) (x L i j v : Nat) : Prop :=
  mergeSuffix f L i v ∨ mergeSuffix (fun a => f a+x) L j v

def mergeChosen (f : Nat → Nat) (x i j : Nat) (shifted : Bool) : Nat :=
  if shifted then f j+x else f i

def MergeIncreasing (f : Nat → Nat) (L : Nat) : Prop :=
  ∀ a b, a<b → b<L → f a<f b

theorem merge_suffix_empty (f : Nat → Nat) (L v : Nat) :
    ¬mergeSuffix f L L v := by
  rintro ⟨a,h,h',_⟩
  omega

theorem merge_suffix_step {f : Nat → Nat} {L i v : Nat} (hi : i<L) :
    mergeSuffix f L i v ↔ v=f i ∨ mergeSuffix f L (i+1) v := by
  constructor
  · rintro ⟨a,h,h',eq⟩
    by_cases ha : a=i
    · exact Or.inl (by rw [eq,ha])
    · exact Or.inr ⟨a,by omega,h',eq⟩
  · rintro (eq|⟨a,h,h',eq⟩)
    · exact ⟨i,Nat.le_refl _,hi,eq⟩
    · exact ⟨a,by omega,h',eq⟩

theorem merge_suffix_strict {f : Nat → Nat} {L i j v : Nat}
    (inc : MergeIncreasing f L) (ij : i<j) (h : mergeSuffix f L j v) : f i<v := by
  obtain ⟨a,ha,hL,rfl⟩ := h
  exact inc i a (by omega) hL

theorem merge_suffix_lower {f : Nat → Nat} {L i j v : Nat}
    (inc : MergeIncreasing f L) (ij : i≤j) (h : mergeSuffix f L j v) : f i≤v := by
  obtain ⟨a,ha,hL,rfl⟩ := h
  by_cases eq : i=a
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (inc i a (by omega) hL)

theorem merge_shift_increasing {f : Nat → Nat} {L : Nat}
    (inc : MergeIncreasing f L) (x : Nat) :
    MergeIncreasing (fun a => f a+x) L :=
  fun i j hi hj => Nat.add_lt_add_right (inc i j hi hj) x

/-- A physical selection removes precisely its emitted key; every key in
    the new remaining union is strictly larger. In particular the equal
    case consumes both heads and cannot emit the same key again. -/
theorem merge_action_keys {f : Nat → Nat} {x L i j i' j' : Nat} {shifted : Bool}
    (inc : MergeIncreasing f L) (act : MergeAction f x L i j i' j' shifted) :
    (∀ v, mergeKeyUnion f x L i j v ↔
      v=mergeChosen f x i j shifted ∨ mergeKeyUnion f x L i' j' v) ∧
    (∀ v, mergeKeyUnion f x L i' j' v → mergeChosen f x i j shifted<v) := by
  have sinc := merge_shift_increasing inc x
  cases act with
  | leftOnly hi =>
    constructor
    · intro v
      simp [mergeKeyUnion,mergeChosen,merge_suffix_step hi,merge_suffix_empty]
    · intro v hv
      change f _ < v
      rcases hv with h|h
      · exact merge_suffix_strict inc (by omega) h
      · exact False.elim (merge_suffix_empty _ _ _ h)
  | rightOnly hj =>
    constructor
    · intro v
      simp [mergeKeyUnion,mergeChosen,merge_suffix_step hj,merge_suffix_empty]
    · intro v hv
      change f _+x < v
      rcases hv with h|h
      · exact False.elim (merge_suffix_empty _ _ _ h)
      · have ht := merge_suffix_strict (f:=fun a => f a+x) sinc (Nat.lt_succ_self _) h
        exact ht
  | left hi hj comp =>
    constructor
    · intro v
      simp [mergeKeyUnion,mergeChosen,merge_suffix_step hi,or_assoc]
    · intro v hv
      change f _ < v
      rcases hv with h|h
      · exact merge_suffix_strict inc (by omega) h
      · have hl := merge_suffix_lower sinc (Nat.le_refl _) h
        omega
  | right hi hj comp =>
    constructor
    · intro v
      simp [mergeKeyUnion,mergeChosen,merge_suffix_step hj,or_assoc,or_left_comm,or_comm]
    · intro v hv
      change f _+x < v
      rcases hv with h|h
      · have hl := merge_suffix_lower inc (Nat.le_refl _) h
        omega
      · have ht := merge_suffix_strict (f:=fun a => f a+x) sinc (Nat.lt_succ_self _) h
        exact ht
  | equal hi hj comp =>
    constructor
    · intro v
      simp [mergeKeyUnion,mergeChosen,merge_suffix_step hi,merge_suffix_step hj,
        ←comp,or_assoc,or_left_comm,or_comm]
    · intro v hv
      change f _ < v
      rcases hv with h|h
      · exact merge_suffix_strict inc (by omega) h
      · have hl := merge_suffix_strict (f:=fun a => f a+x) sinc (Nat.lt_succ_self _) h
        change f _ + x < v at hl
        omega

/-- A full physical merge schedule has strictly increasing keys and
    exact coverage of the initial remaining streams. -/
theorem merge_schedule_keys {f : Nat → Nat} {g : Nat → BitVec w}
    {x L i j : Nat} {bit : BitVec w} {rows : List (IndexedRow w)}
    (inc : MergeIncreasing f L) (plan : MergeSchedule f g x L bit i j rows) :
    Stage48.Increasing (rows.map Prod.fst) ∧
    ∀ v, v ∈ rows.map Prod.fst ↔ mergeKeyUnion f x L i j v := by
  induction plan with
  | done =>
    simp [mergeKeyUnion,merge_suffix_empty,Stage48.Increasing]
  | @more i j i' j' shifted rest act tail ih =>
    obtain ⟨part,strict⟩ := merge_action_keys inc act
    have eq : (mergeRow f g x bit i j shifted).1=mergeChosen f x i j shifted := by
      cases shifted <;> rfl
    constructor
    · unfold Stage48.Increasing
      rw [List.map_cons,List.pairwise_cons,eq]
      exact ⟨fun v hv => strict v ((ih.2 v).mp hv),ih.1⟩
    · intro v
      rw [List.map_cons,List.mem_cons,eq,ih.2 v,part v]

/-- A schedule for a complete selected-item merge fits whenever the
    actual next support fits, not merely whenever twice the old length
    fits. This is the required collision-sensitive capacity charge. -/
theorem merge_schedule_capacity {f : Nat → Nat} {g : Nat → BitVec w}
    {x L : Nat} {bit : BitVec w} {rows : List (IndexedRow w)}
    (weights : List Nat) (inc : MergeIncreasing f L)
    (cover : ∀ v, mergeSuffix f L 0 v ↔ v ∈ Stage48.supp weights)
    (plan : MergeSchedule f g x L bit 0 0 rows) :
    rows.length ≤ Stage48.width (x::weights) := by
  obtain ⟨ord,spec⟩ := merge_schedule_keys inc plan
  have sub : rows.map Prod.fst ⊆ Stage48.supp (x::weights) := by
    intro v hv
    apply (Stage48.step x weights v).mpr
    rcases (spec v).mp hv with h|h
    · exact Or.inl ((cover v).mp h)
    · obtain ⟨a,ha,hL,eq⟩ := h
      change v=f a+x at eq
      exact Or.inr ⟨f a,(cover _).mp ⟨a,ha,hL,rfl⟩,by omega⟩
  have nd : (rows.map Prod.fst).Nodup := ord.imp (fun h => Nat.ne_of_lt h)
  simpa only [List.length_map] using nd.length_le_of_subset sub

#print axioms merge_action_keys
#print axioms merge_schedule_keys
#print axioms merge_schedule_capacity

/-- Data at the actual selected-item PC 34, before the nine setup
    instructions.  The source and destination buffers are disjoint; the
    destination may be dirty.  All quantities are original register
    values, not hypothetical scratch registers after the setup. -/
structure SelectedData (m : Mem w) (f : Nat → Nat) (g : Nat → BitVec w)
    (A B C L x : Nat) (bit : BitVec w) : Prop where
  srcSafe : 128≤A
  dstSafe : 128≤B
  srcRoom : A+2*C<2^w
  dstRoom : B+2*C<2^w
  separate : A+2*C≤B ∨ B+2*C≤A
  width : L≤C
  fence : (m 127).toNat≤B
  src : (m 29).toNat=A
  dst : (m 30).toNat=B
  len : (m 31).toNat=L
  cap : (m 21).toNat=C
  ptr : 128≤(m 27).toNat
  weight : (m (m 27).toNat).toNat=x
  marker : m 26=bit
  one : (m 82).toNat=1
  zero : m 83=0
  key : ∀ i, i<L → (m (A+i)).toNat=f i
  mask : ∀ i, i<L → m (A+C+i)=g i
  fit : ∀ i, i<L → f i+x<2^w

/-- Actual selected iteration from PC34 through the complete deduplicating
    merge and bank swap, ending at PC76 (the shared original-index
    increment).  In particular this is not a statement about a separately
    constructed output array. Capacity is the exact next support width. -/
theorem direct_selected_merge_trace {f : Nat → Nat} {g : Nat → BitVec w}
    {A B C L x : Nat} {bit : BitVec w}
    (h : SelectedData m f g A B C L x bit)
    (inc : MergeIncreasing f L) (weights : List Nat)
    (cover : ∀ v, mergeSuffix f L 0 v ↔ v ∈ Stage48.supp weights)
    (cap : Stage48.width (x::weights)≤C)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ rows : List (IndexedRow w), ∃ t≤20*C+16, ∃ u,
      Traced P ρ ⟨p+34,r,m⟩ t ⟨p+76,r,u⟩ ∧
      MergeSchedule f g x L bit 0 0 rows ∧ rows.length≤C ∧
      Stage48.Increasing (rows.map Prod.fst) ∧
      (∀ v, v ∈ rows.map Prod.fst ↔ v ∈ Stage48.supp (x::weights)) ∧
      (u 29).toNat=B ∧ (u 30).toNat=A ∧ (u 31).toNat=rows.length ∧
      (∀ a row, rows[a]?=some row →
        (u (B+a)).toNat=row.1 ∧ u (B+C+a)=row.2) ∧
      (∀ a, a≠29 → a≠30 → a≠31 → a≠33 → a≠34 →
        (a<105 ∨ 117<a) → (a<B ∨ B+2*C≤a) → u a=m a) := by
  have hA := h.srcSafe
  have hB := h.dstSafe
  have ha := h.srcRoom
  have hb := h.dstRoom
  have hL := h.width
  obtain ⟨v,tv,v105,v106,v107,v108,v109,v110,v111,v117,fv⟩ :=
    direct_prepare_selected (m:=m) (ρ:=ρ) e r h.ptr h.zero
  have fr (a : Nat) (ha : a≠33) (hb : a<105 ∨ 111<a) (hc : a≠117) :
      v a=m a := fv a ha hb hc
  have z : (v 83).toNat=0 := by rw [fr 83 (by decide) (by decide) (by decide),h.zero]; rfl
  have vp : MergePosition v f g A B C L x bit 0 0 0 := by
    refine ⟨⟨hA,hB,ha,hb,h.separate,hL,?_,?_,?_,?_,?_,?_,?_,z,?_,?_,h.fit⟩,?_,?_,?_,by omega,by omega,by omega⟩
    · rw [fr 127 (by decide) (by decide) (by decide)]; exact h.fence
    · rw [v107]; exact alloc_add_exact h.src h.len (by omega)
    · rw [v109]; exact h.weight
    · rw [v110]; exact h.marker
    · rw [v111]; exact h.cap
    · rw [v117]; exact alloc_add_exact h.dst h.cap (by omega)
    · rw [fr 82 (by decide) (by decide) (by decide)]; exact h.one
    · intro i hi; rw [fr _ (by omega) (by omega) (by omega)]; exact h.key i hi
    · intro i hi; rw [fr _ (by omega) (by omega) (by omega)]; exact h.mask i hi
    · rw [v105,Nat.add_zero]; exact h.src
    · rw [v106,Nat.add_zero]; exact h.src
    · rw [v108,Nat.add_zero]; exact h.dst
  obtain ⟨rows,plan⟩ := merge_schedule_exists f g x L bit 0 0 (by omega) (by omega)
  have hc : rows.length≤C := Nat.le_trans (merge_schedule_capacity weights inc cover plan) cap
  obtain ⟨s,hs,q,tq,hq,rq,fq⟩ := direct_merge_all plan vp (by simpa using hc) e r
  have keep (a : Nat) (ha : a≠33) (hb : a<105 ∨ 117<a)
      (hf : a<B ∨ B+2*C≤a) : q a=m a := by
    rw [fq a (by unfold MergeStable; omega) (by omega) (by omega),fr a ha (by omega) (by omega)]
  have zeroq : q 83=0 := (keep 83 (by decide) (by decide) (by omega)).trans h.zero
  have q29 : (q 29).toNat=A := by rw [keep 29 (by decide) (by decide) (by omega)]; exact h.src
  have q30 : (q 30).toNat=B := by rw [keep 30 (by decide) (by decide) (by omega)]; exact h.dst
  obtain ⟨u,tu,u31,u29,u30,fu⟩ := direct_swap (m:=q) (ρ:=ρ) e r zeroq
  obtain ⟨ord,spec⟩ := merge_schedule_keys inc plan
  refine ⟨rows,9+s+4,by omega,u,(tv.join tq).join tu,plan,hc,ord,?_,?_,?_,?_,?_,?_⟩
  · intro y; rw [spec y,Stage48.step]; constructor
    · intro hy; rcases hy with h|h
      · exact Or.inl ((cover y).mp h)
      · obtain ⟨i,hi,hL,eq⟩ := h
        change y=f i+x at eq
        exact Or.inr ⟨f i,(cover _).mp ⟨i,hi,hL,rfl⟩,by omega⟩
    · intro hy; rcases hy with h|⟨z,h,eq⟩
      · exact Or.inl ((cover y).mpr h)
      · obtain ⟨i,hi,hL,hz⟩ := (cover z).mpr h
        refine Or.inr ⟨i,hi,hL,?_⟩
        change y=f i+x
        omega
  · rw [u29]; exact q30
  · rw [u30]; exact q29
  · rw [u31]
    have hh : (q 108).toNat=B+rows.length := by simpa using hq.dest
    rw [route_sub_exact hh q30 (by omega)]
    omega
  · intro a row hr
    obtain ⟨hk,hm⟩ := rq a row hr
    simp only [Nat.zero_add,Nat.add_zero] at hk hm
    rw [fu _ (by omega) (by omega) (by omega) (by omega),
      fu _ (by omega) (by omega) (by omega) (by omega)]
    exact ⟨hk,hm⟩
  · intro a h1 h2 h3 h4 h5 h6 h7
    rw [fu a h3 h1 h2 h5]
    exact keep a h4 h6 h7

/-- The actual merge schedule preserves any row predicate closed under
    the exact shifted-mask operation.  For indexed subset witnesses,
    instantiate this with the original-index weighted sum invariant;
    the caller must prove fresh-bit disjointness. -/
theorem merge_schedule_row_property {f : Nat → Nat} {g : Nat → BitVec w}
    {x L i j : Nat} {bit : BitVec w} {rows : List (IndexedRow w)}
    (plan : MergeSchedule f g x L bit i j rows)
    (good : IndexedRow w → Prop)
    (old : ∀ k, k<L → good (f k,g k))
    (shifted : ∀ k, k<L → good (f k+x,g k ||| bit)) :
    ∀ z ∈ rows, good z := by
  induction plan with
  | done => simp
  | @more i j i' j' take rest act tail ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · cases act with
      | leftOnly hi => exact old _ hi
      | rightOnly hj => exact shifted _ hj
      | left hi hj comp => exact old _ hi
      | right hi hj comp => exact shifted _ hj
      | equal hi hj comp => exact old _ hi
    · exact ih z hz

#print axioms direct_selected_merge_trace
#print axioms merge_schedule_row_property
/-- Sum using original physical bit indices; no reindexing of the split. -/
def indexedSum51 {w : Nat} (a : Nat → Nat) (z : BitVec w) : Nat → Nat
  | 0 => 0
  | k+1 => indexedSum51 a z k + if z.getLsbD k then a k else 0

theorem indexedSum51_disjoint {w : Nat} (a : Nat → Nat) (z y : BitVec w) (k : Nat)
    (h : ∀ i, i<k → (z.getLsbD i && y.getLsbD i)=false) :
    indexedSum51 a (z ||| y) k = indexedSum51 a z k + indexedSum51 a y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hk := h k (by omega)
    simp only [indexedSum51,hh,BitVec.getLsbD_or]
    cases hz : z.getLsbD k <;> cases hy : y.getLsbD k <;>
      simp [hz,hy] at hk ⊢ <;> omega

theorem indexedSum51_tied {w n : Nat} (x : Instance n) (rho : Nat → BitVec w)
    (r N : Nat) (z : BitVec w) (k : Nat) :
    indexedSum51 (Stage49.Ties.transformed x rho r N) z k =
      Stage49.Ties.scale n N * Stage48.RAM.total x z.toNat k +
        indexedSum51 (Stage49.Ties.tie rho r N) z k := by
  induction k with
  | zero => simp [indexedSum51,Stage48.RAM.total]
  | succ k ih =>
    simp only [indexedSum51,Stage48.RAM.total,BitVec.testBit_toNat,ih]
    by_cases hz : z.getLsbD k = true
    · simp only [if_pos hz,Stage49.Ties.transformed,Nat.mul_add]
      have hw : SpeedrunDraft.weight x k=Stage48.RAM.item x k := rfl
      rw [hw,Nat.mul_comm (Stage48.RAM.item x k) (Stage49.Ties.scale n N)] <;> omega
    · simp only [if_neg hz,Nat.add_zero]

theorem indexedSum51_tie_bound {w : Nat} (rho : Nat → BitVec w)
    (r N : Nat) (z : BitVec w) (k : Nat) (hN : 0<N) :
    indexedSum51 (Stage49.Ties.tie rho r N) z k ≤ k*N := by
  induction k with
  | zero => simp [indexedSum51]
  | succ k ih =>
    rw [indexedSum51,Nat.succ_mul]
    have hi : Stage49.Ties.tie rho r N k ≤ N := by
      unfold Stage49.Ties.tie
      have := Nat.mod_lt ((rho (r+k)).toNat) hN
      omega
    split <;> omega

/-- Exact arithmetic witness bridge used by the final direct scan:
the physical representative masks must be disjoint and encode the tied
keys. A hit anywhere in the full tie window is a valid original mask.
This does not assume isolation of the minimum tie. -/
theorem direct_indexed_window51 {w n : Nat} (x : Instance n)
    (rho : Nat → BitVec w) (r N : Nat) (z y : BitVec w) (a b : Nat)
    (hN : 0<N)
    (hd : ∀ i, i<n → (z.getLsbD i && y.getLsbD i)=false)
    (ha : a=indexedSum51 (Stage49.Ties.transformed x rho r N) z n)
    (hb : b=indexedSum51 (Stage49.Ties.transformed x rho r N) y n)
    (lo : Stage49.Ties.scale n N*x.t ≤ a+b)
    (hi : a+b < Stage49.Ties.scale n N*(x.t+1)) :
    Stage48.RAM.total x (z ||| y).toNat n=x.t := by
  let C := Stage49.Ties.scale n N
  let S := Stage48.RAM.total x (z ||| y).toNat n
  let E := indexedSum51 (Stage49.Ties.tie rho r N) (z ||| y) n
  have he : E<C := by
    have h := indexedSum51_tie_bound rho r N (z ||| y) n hN
    unfold E C Stage49.Ties.scale
    omega
  have eq : a+b=C*S+E := by
    rw [ha,hb,←indexedSum51_disjoint _ _ _ _ hd,indexedSum51_tied]
  change C*x.t≤a+b at lo
  change a+b<C*(x.t+1) at hi
  rw [eq] at lo hi
  change S=x.t
  by_cases hs : S<x.t
  · have h := Nat.mul_le_mul_left C (show S+1≤x.t by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  · by_cases ht : x.t<S
    · have h := Nat.mul_le_mul_left C (show x.t+1≤S by omega)
      omega
    · omega

#print axioms indexedSum51_disjoint
#print axioms indexedSum51_tied
#print axioms indexedSum51_tie_bound
#print axioms direct_indexed_window51

end Stage51.Composition
