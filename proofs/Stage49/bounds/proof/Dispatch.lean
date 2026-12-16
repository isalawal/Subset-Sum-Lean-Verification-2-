import Submission.BootstrapSimulation

/-!
A concrete two-exit dispatcher for the official word RAM. The first 36
instructions preserve all input data in the certified copy buffer. The next
25 dispatch on the dimension and each copied word including the target.
-/
namespace Stage49.Bounds
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def guarded (n b : Nat) : Prop := 2^256 ≤ n ∧ b < 2^(n/100000000)

instance (n b : Nat) : Decidable (guarded n b) := by
  unfold guarded
  infer_instance

def dispatch (slow fast : Nat) : List Instr := fallback.take 36 ++
  [ -- 36..44. Compute n from [0] = n+2 and compare n >> 256 with 1.
    .one 3, .sub 4 3 3, .add 5 3 3, .sub 6 0 5, .mul 7 5 5,
    .mul 8 7 7, .mul 8 8 8, .shr 9 6 8, .blt 9 3 slow,
    -- 45..54. Compute 10^8, then 2^floor(n/10^8)-1, then 128 n.
    .add 7 7 7, .add 7 7 5, .mul 7 7 7, .mul 7 7 7, .mul 7 7 7,
    .div 7 6 7, .shl 7 3 7, .sub 7 7 3, .sub 8 2 6, .sub 8 8 3,
    -- 55..60. Compare each word's bit length, stop before the sentinel.
    .load 9 8, .shr 9 9 7, .blt 4 9 slow, .add 8 8 3, .blt 8 2 55, .blt 4 3 fast ]

theorem dispatch_length (slow fast : Nat) : (dispatch slow fast).length = 61 := rfl

private theorem join {w : Nat} {P : List Instr} {ρ : Nat → BitVec w}
    {s₀ s₁ s₂ : Config w} {k t : Nat}
    (h : drive P ρ k s₀ = .running s₁) (h' : drive P ρ t s₁ = .running s₂) :
    drive P ρ (k+t) s₀ = .running s₂ := by rw [drive_add, h]; exact h'

private theorem copy_rank (slow fast : Nat) (tail : List Instr) {w : Nat}
    (ρ : Nat → BitVec w) (k n i : Nat) (m input : Nat → BitVec w)
    (h : CopyRep m input n (128*n) i) (hk : i+k=n+2) :
    ∃ m', drive (dispatch slow fast ++ tail) ρ (7*k+3) ⟨27,0,m⟩ = .running ⟨36,0,m'⟩ ∧
      CopyRep m' input n (128*n) (n+2) := by
  let P := dispatch slow fast ++ tail
  induction k generalizing i m with
  | zero =>
    have hi : i=n+2 := by omega
    subst i
    obtain ⟨hex, hrep⟩ := copy_ram_exit ρ 0 h
    have h1 : drive P ρ 1 ⟨27,0,m⟩ = drive fallback ρ 1 ⟨27,0,m⟩ := rfl
    have h2 : drive P ρ 2 ⟨28,0,m⟩ = drive fallback ρ 2 ⟨28,0,m⟩ := rfl
    have hc : ¬ m 1 < m 0 := by rw [BitVec.lt_def,h.end_cell,h.source_cell]; omega
    refine ⟨_, ?_, hrep⟩
    change drive P ρ (1+2) ⟨27,0,m⟩ = _
    rw [drive_add,h1,prefix_at_27_28]
    rw [show 3=1+2 by decide,drive_add,prefix_at_27_28] at hex
    simp only [ite_eq_right hc] at hex ⊢
    exact h2.trans hex
  | succ k ih =>
    have hi : i < n+2 := by omega
    obtain ⟨m',hm',hrep⟩ := ih (i+1) _ (copy_rep_next h hi) (by omega)
    have h1 : drive P ρ 1 ⟨27,0,m⟩ = drive fallback ρ 1 ⟨27,0,m⟩ := rfl
    have h6 : drive P ρ 6 ⟨30,0,m⟩ = drive fallback ρ 6 ⟨30,0,m⟩ := rfl
    have hc : m 1 < m 0 := by rw [BitVec.lt_def,h.end_cell,h.source_cell]; exact hi
    have he := copy_ram_next ρ 0 h hi
    have hstep : drive P ρ (1+6) ⟨27,0,m⟩ = .running ⟨27,0,copyAdvance m⟩ := by
      rw [drive_add,h1,prefix_at_27_28]
      rw [show 7=1+6 by decide,drive_add,prefix_at_27_28] at he
      simp only [hc,ite_true] at he ⊢
      exact h6.trans he
    refine ⟨m',?_,hrep⟩
    rw [show 7*(k+1)+3 = (1+6)+(7*k+3) by omega]
    exact join hstep hm'

theorem dispatch_copy (slow fast : Nat) (tail : List Instr) {n : Nat}
    (x : Instance n) (hn : 2 ≤ n) (ρ : Nat → BitVec (wordLength n x.bits)) :
    ∃ m, drive (dispatch slow fast ++ tail) ρ (7*n+16) ⟨0,0,loadWords _ x.input⟩ =
      .running ⟨36,0,m⟩ ∧ CopyRep m (loadWords _ x.input) n (128*n) (n+2) := by
  let input := loadWords (wordLength n x.bits) x.input
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have hs := bootstrap_official_safe n x.bits hn hb
  have heq : drive (dispatch slow fast ++ tail) ρ 27 ⟨0,0,input⟩ =
      drive fallback ρ 27 ⟨0,0,input⟩ := rfl
  have h0 : (input 0).toNat = n := by
    change n % 2^(wordLength n x.bits) = n
    exact Nat.mod_eq_of_lt (by omega)
  have hone : (1 : BitVec (wordLength n x.bits)).toNat = 1 := by
    change 1 % 2^(wordLength n x.bits) = 1
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨m,hd,hr⟩ := copy_rank slow fast tail ρ (n-2) n 4 _ _
    (bootstrap_rep input hn hs h0 hone) (by omega)
  refine ⟨m,?_,hr⟩
  rw [show 7*n+16=27+(7*(n-2)+3) by omega]
  exact join (heq.trans (bootstrap_drive ρ 0 input)) hd

/-- We test word i against the *integer* threshold 2^window. The instruction
computes an unsigned right shift, so this threshold never has to fit in a word. -/
def window (n : Nat) := 2^(n/100000000)-1

def Pass {w : Nat} (input : Nat → BitVec w) (n i : Nat) : Prop :=
  ∀ j, i ≤ j → j < n+1 → (input (j+1)).toNat < 2^window n

private theorem fold_lt (xs : List Nat) (t y : Nat) :
    xs.foldl max t < y ↔ ∀ v ∈ xs ++ [t], v < y := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · intro h v hv
      have hm := h (max t a) (Or.inr rfl)
      rcases hv with he | he | he
      · omega
      · exact h v (Or.inl he)
      · omega
    · intro h v hv
      have ht := h t (Or.inr (Or.inr rfl))
      have ha := h a (Or.inl rfl)
      rcases hv with he | he
      · exact h v (Or.inr (Or.inl he))
      · omega

private theorem copied_lt {n : Nat} (x : Instance n) (y : Nat) :
    (∀ j, j < n+1 → (loadWords (wordLength n x.bits) x.input (j+1)).toNat < y) ↔
    x.maxValue < y := by
  let values := List.ofFn x.a ++ [x.t]
  have hl : values.length = n+1 := by simp [values]
  have hr (j : Nat) (hj : j < values.length) :
      (loadWords (wordLength n x.bits) x.input (j+1)).toNat = values[j] := by
    have hv : x.maxValue < 2^x.bits := Nat.lt_log2_self
    have hb := (fold_lt (List.ofFn x.a) x.t (2^x.bits)).mp hv _
      (show values[j] ∈ values from List.getElem_mem hj)
    have he : x.bits ≤ wordLength n x.bits := by unfold wordLength; omega
    rw [loadWords, BitVec.toNat_ofNat, Instance.input, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_eq_getElem hj]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (stage_pow_mono he))
  rw [Instance.maxValue,fold_lt]
  constructor
  · intro h v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    rw [← hr j hj]
    exact h j (by rw [←hl]; exact hj)
  · intro h j hj
    rw [hr j (by omega)]
    exact h _ (List.getElem_mem _)

theorem pass_iff {n : Nat} (x : Instance n) (hn : 2 ≤ n) :
    Pass (loadWords (wordLength n x.bits) x.input) n 0 ↔ x.bits < 2^(n/100000000) := by
  have hp : x.maxValue ≠ 0 := by
    intro he
    have h := (fold_lt (List.ofFn x.a) x.t 1).mp
      (show x.maxValue < 1 by omega)
    let i : Fin n := ⟨0,by omega⟩
    have hm := h (x.a i) (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    have := x.pos i
    omega
  simp only [Pass, Nat.zero_le, forall_const]
  rw [copied_lt x, ←Nat.log2_lt hp, Instance.bits, window]
  omega

private theorem preserve {w n : Nat} {m input m' : Nat → BitVec w}
    (_hn : 2 ≤ n) (h : CopyRep m input n (128*n) (n+2))
    (hf : ∀ j, j ≤ 2 ∨ 10 ≤ j → m' j = m j) :
    CopyRep m' input n (128*n) (n+2) := by
  refine ⟨h.first,h.last,h.base,h.safe,h.one,?_,?_,?_,?_,?_⟩
  · rw [hf _ (by omega),h.end_cell]
  · rw [hf _ (by omega),h.source_cell]
  · rw [hf _ (by omega),h.dest_cell]
  · intro j hj hv
    rw [hf _ (by omega)]
    exact h.copied j hj hv
  · omega

private theorem right_nat {w : Nat} (x y : BitVec w) :
    (x >>> y).toNat = x.toNat / 2^y.toNat := by
  change (x >>> y.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

def start {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 3 1
  let m := scanWrite m 4 (m 3 - m 3)
  let m := scanWrite m 5 (m 3 + m 3)
  let m := scanWrite m 6 (m 0 - m 5)
  let m := scanWrite m 7 (m 5 * m 5)
  let m := scanWrite m 8 (m 7 * m 7)
  let m := scanWrite m 8 (m 8 * m 8)
  scanWrite m 9 (m 6 >>> m 8)

/-- The initial size test is exact, even when the word itself has fewer than 256 bits. -/
private theorem start_ok {w n : Nat} {m input : Nat → BitVec w} (hn : 2 ≤ n)
    (h : CopyRep m input n (128*n) (n+2)) :
    CopyRep (start m) input n (128*n) (n+2) ∧
    (start m 3).toNat = 1 ∧ (start m 4).toNat = 0 ∧ (start m 5).toNat = 2 ∧
    (start m 6).toNat = n ∧ (start m 7).toNat = 4 ∧
    (start m 9 < start m 3 ↔ n < 2^256) := by
  have hw := h.safe
  have h1 := h.one
  have h0 := h.end_cell
  have h2 : ((1 : BitVec w)+1).toNat = 2 := by rw [scan_nat_add _ _ (by omega), h1]
  have h4 : (((1 : BitVec w)+1)* (1+1)).toNat = 4 := by
    rw [BitVec.toNat_mul,h2,Nat.mod_eq_of_lt (by omega)]
  let z : BitVec w := ((1 : BitVec w)+1)*(1+1)
  have h16 : (z*z).toNat = 16 := by rw [BitVec.toNat_mul,h4,Nat.mod_eq_of_lt (by omega)]
  have h256 : ((z*z)*(z*z)).toNat = 256 := by
    rw [BitVec.toNat_mul,h16,Nat.mod_eq_of_lt (by omega)]
  have h6 : (m 0 - (1+1)).toNat = n := by rw [scan_nat_sub _ _ (by omega), h0,h2]; omega
  refine ⟨preserve hn h ?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp only [start,scanWrite]
    repeat rw [ite_eq_right (by omega)]
  · exact h1
  · simp [start,scanWrite]
  · exact h2
  · exact h6
  · exact h4
  · change (m 0 - (1+1)) >>> ((z*z)*(z*z)) < (1 : BitVec w) ↔ _
    rw [BitVec.lt_def,right_nat,h6,h256,h1,Nat.div_lt_iff_lt_mul (stage_pow_pos _),Nat.one_mul]

def prepare {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 7 (m 7 + m 7)
  let m := scanWrite m 7 (m 7 + m 5)
  let m := scanWrite m 7 (m 7 * m 7)
  let m := scanWrite m 7 (m 7 * m 7)
  let m := scanWrite m 7 (m 7 * m 7)
  let m := scanWrite m 7 (m 6 / m 7)
  let m := scanWrite m 7 (m 3 <<< m 7)
  let m := scanWrite m 7 (m 7 - m 3)
  let m := scanWrite m 8 (m 2 - m 6)
  scanWrite m 8 (m 8 - m 3)

/-- All data required at the head of the scan. -/
private structure Loop {w : Nat} (m input : Nat → BitVec w) (n i : Nat) : Prop where
  copied : CopyRep m input n (128*n) (n+2)
  one : (m 3).toNat = 1
  zero : (m 4).toNat = 0
  cut : (m 7).toNat = window n
  addr : (m 8).toNat = 128*n+i

private theorem prepare_ok {n b : Nat} {m input : Nat → BitVec (wordLength n b)}
    (hn : 2 ≤ n) (hbig : 2^256 ≤ n)
    (h : CopyRep m input n (128*n) (n+2))
    (h1 : (m 3).toNat = 1) (h0 : (m 4).toNat = 0)
    (h2 : (m 5).toNat = 2) (h6 : (m 6).toNat = n) (h4 : (m 7).toNat = 4) :
    Loop (prepare m) input n 0 := by
  let w := wordLength n b
  have hw := h.safe
  have hb : 100000000 < 2^w := by unfold w; omega
  let d := m 7 + m 7 + m 5
  let d2 := d*d
  let d4 := d2*d2
  let d8 := d4*d4
  have hd : d.toNat = 10 := by
    have h8 : (m 7 + m 7).toNat = 8 := by rw [scan_nat_add _ _ (by omega),h4]
    unfold d
    rw [scan_nat_add _ _ (by omega),h8,h2]
  have hd2 : d2.toNat = 100 := by
    unfold d2
    rw [BitVec.toNat_mul, hd, Nat.mod_eq_of_lt (by omega)]
  have hd4 : d4.toNat = 10000 := by
    unfold d4
    rw [BitVec.toNat_mul, hd2, Nat.mod_eq_of_lt (by omega)]
  have hd8 : d8.toNat = 100000000 := by
    unfold d8
    rw [BitVec.toNat_mul, hd4, Nat.mod_eq_of_lt (by omega)]
  have he : (m 6 / d8).toNat = n/100000000 := by rw [BitVec.toNat_udiv,h6,hd8]
  have hshift : (m 3 <<< (m 6/d8)).toNat = 2^(n/100000000) := by
    change (m 3 <<< (m 6/d8).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,h1,he,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega))
  have hpos := stage_pow_pos (n/100000000)
  have hp : (m 2).toNat = 128*n+n+1 := by have := h.dest_cell; omega
  have hp' : (m 2 - m 6).toNat = 128*n+1 := by rw [scan_nat_sub _ _ (by omega)]; omega
  refine ⟨preserve hn h ?_, h1, h0, ?_, ?_⟩
  · intro j hj
    simp only [prepare,scanWrite]
    repeat rw [ite_eq_right (by omega)]
  · change ((m 3 <<< (m 6 / d8)) - m 3).toNat = _
    rw [scan_nat_sub _ _ (by omega),hshift,h1,window]
  · change (m 2 - m 6 - m 3).toNat = _
    rw [scan_nat_sub _ _ (by omega)]
    omega

def probe {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 9 (m (m 8).toNat)
  scanWrite m 9 (m 9 >>> m 7)

def next {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite (probe m) 8 (m 8 + m 3)

private theorem probe_ok {w n i : Nat} {m input : Nat → BitVec w}
    (hn : 2 ≤ n) (hi : i < n+1) (h : Loop m input n i) :
    CopyRep (probe m) input n (128*n) (n+2) ∧
    (¬ probe m 4 < probe m 9 ↔ (input (i+1)).toNat < 2^window n) := by
  refine ⟨preserve hn h.copied ?_, ?_⟩
  · intro j hj
    simp only [probe,scanWrite]
    repeat rw [ite_eq_right (by omega)]
  · have hc := h.copied.copied (i+1) (by omega) (by omega)
    rw [show 128*n+(i+1)-1=128*n+i by omega] at hc
    change (¬ m 4 < (m (m 8).toNat >>> m 7)) ↔ _
    rw [BitVec.lt_def,right_nat,h.addr,h.zero,h.cut,hc, Nat.not_lt, Nat.le_zero,
        Nat.div_eq_zero_iff]
    have := stage_pow_pos (window n)
    omega

private theorem next_ok {w n i : Nat} {m input : Nat → BitVec w}
    (hn : 2 ≤ n) (hi : i < n+1) (h : Loop m input n i) :
    Loop (next m) input n (i+1) ∧
    (next m 8 < next m 2 ↔ i+1 < n+1) ∧ next m 4 < next m 3 := by
  have hs := h.copied.safe
  have hp := h.addr
  have hu := h.one
  have hv : (next m 8).toNat = 128*n+(i+1) := by
    change (m 8 + m 3).toNat = _
    rw [scan_nat_add _ _ (by omega)]
    omega
  have hr : CopyRep (next m) input n (128*n) (n+2) := by
    apply preserve hn h.copied
    intro j hj
    simp only [next,probe,scanWrite]
    repeat rw [ite_eq_right (by omega)]
  refine ⟨⟨hr,h.one,h.zero,h.cut,hv⟩,?_,?_⟩
  · rw [BitVec.lt_def,hv,hr.dest_cell]; omega
  · change m 4 < m 3
    rw [BitVec.lt_def,h.zero,h.one]
    decide

open scoped Classical in
private theorem scan (slow fast : Nat) (tail : List Instr) {w : Nat} (ρ : Nat → BitVec w)
    {n : Nat} (hn : 2 ≤ n) (k i : Nat) (hk : i+k=n)
    (m input : Nat → BitVec w) (h : Loop m input n i) :
    ∃ t m', t ≤ 5*(k+1)+1 ∧
      drive (dispatch slow fast ++ tail) ρ t ⟨55,0,m⟩ =
        .running ⟨if Pass input n i then fast else slow,0,m'⟩ ∧
      CopyRep m' input n (128*n) (n+2) := by
  let P := dispatch slow fast ++ tail
  suffices step : ∀ i k, i+k=n → ∀ m : Nat → BitVec w, Loop m input n i →
      (i+1 < n+1 →
        ∃ t m', t ≤ 5*k+1 ∧ drive P ρ t ⟨55,0,next m⟩ =
          .running ⟨if Pass input n (i+1) then fast else slow,0,m'⟩ ∧
          CopyRep m' input n (128*n) (n+2)) →
      ∃ t m', t ≤ 5*(k+1)+1 ∧ drive P ρ t ⟨55,0,m⟩ =
        .running ⟨if Pass input n i then fast else slow,0,m'⟩ ∧
        CopyRep m' input n (128*n) (n+2) by
    induction k generalizing i m with
    | zero => apply step i 0 hk m h; omega
    | succ k ih =>
      apply step i (k+1) hk m h
      intro _
      exact ih (i+1) (by omega) (next m) (next_ok hn (by omega) h).1
  clear i k hk m h
  intro i k hk m h ih
  obtain ⟨hc, hv⟩ := probe_ok hn (by omega) h
  have h3 : drive P ρ 3 ⟨55,0,m⟩ =
      .running ⟨if probe m 4 < probe m 9 then slow else 58,0,probe m⟩ := rfl
  by_cases hb : probe m 4 < probe m 9
  · have hfail : ¬ Pass input n i := fun hp =>
      (hv.mpr (hp i (Nat.le_refl _) (by omega))) hb
    rw [ite_eq_left hb] at h3
    exact ⟨3,probe m,by omega,by rw [ite_eq_right hfail]; exact h3,hc⟩
  rw [ite_eq_right hb] at h3
  have h2 : drive P ρ 2 ⟨58,0,probe m⟩ =
      .running ⟨if next m 8 < next m 2 then 55 else 60,0,next m⟩ := rfl
  have he : Pass input n i ↔ Pass input n (i+1) := by
    constructor
    · intro hp j hj hj'
      exact hp j (by omega) hj'
    · intro hp j hj hj'
      by_cases hi : j=i
      · subst j; exact hv.mp hb
      · exact hp j (by omega) hj'
  obtain ⟨hs, htest, hj⟩ := next_ok hn (by omega) h
  by_cases hl : i+1 < n+1
  · rw [ite_eq_left (htest.mpr hl)] at h2
    obtain ⟨t,m',ht,hd,hr⟩ := ih hl
    refine ⟨3+2+t,m',by omega,?_,hr⟩
    simp only [he]
    exact join (join h3 h2) hd
  · rw [ite_eq_right (mt htest.mp hl)] at h2
    have h1 : drive P ρ 1 ⟨60,0,next m⟩ =
        .running ⟨if next m 4 < next m 3 then fast else 61,0,next m⟩ := rfl
    rw [ite_eq_left hj] at h1
    have hpass : Pass input n i := he.mpr (by intro j hj₁ hj₂; omega)
    refine ⟨3+2+1,next m,by omega,?_,hs.copied⟩
    rw [ite_eq_left hpass]
    exact join (join h3 h2) h1

/-- The concrete dispatcher preserves the entire indexed input, terminates
on every tape and consumes zero random words. Both destinations are absolute. -/
theorem dispatch_drive (slow fast : Nat) (tail : List Instr) {n : Nat}
    (x : Instance n) (hn : 2 ≤ n) (ρ : Nat → BitVec (wordLength n x.bits)) :
    ∃ t m, t ≤ 12*n+41 ∧
      drive (dispatch slow fast ++ tail) ρ t ⟨0,0,loadWords _ x.input⟩ =
        .running ⟨if guarded n x.bits then fast else slow,0,m⟩ ∧
      CopyRep m (loadWords _ x.input) n (128*n) (n+2) := by
  let P := dispatch slow fast ++ tail
  obtain ⟨m,hd,hr⟩ := dispatch_copy slow fast tail x hn ρ
  have h9 : drive P ρ 9 ⟨36,0,m⟩ =
      .running ⟨if start m 9 < start m 3 then slow else 45,0,start m⟩ := rfl
  obtain ⟨hrep,h1,h0,h2,h6,h4,hsmall⟩ := start_ok hn hr
  by_cases hs : n < 2^256
  · have hfail : ¬ guarded n x.bits := fun g => Nat.not_le_of_lt hs g.1
    rw [ite_eq_left (hsmall.mpr hs)] at h9
    refine ⟨7*n+16+9,start m,by omega,?_,hrep⟩
    rw [ite_eq_right hfail]
    exact join hd h9
  rw [ite_eq_right (mt hsmall.mp hs)] at h9
  have h10 : drive P ρ 10 ⟨45,0,start m⟩ = .running ⟨55,0,prepare (start m)⟩ := rfl
  have hloop := prepare_ok hn (Nat.le_of_not_gt hs) hrep h1 h0 h2 h6 h4
  obtain ⟨t,m',ht,hd',hr'⟩ := scan slow fast tail ρ hn n 0 (by omega) _ _ hloop
  refine ⟨7*n+16+9+10+t,m',by omega,?_,hr'⟩
  have he : Pass (loadWords (wordLength n x.bits) x.input) n 0 ↔ guarded n x.bits :=
    (pass_iff x hn).trans ⟨fun hb => ⟨Nat.le_of_not_gt hs,hb⟩,fun hg => hg.2⟩
  by_cases hg : guarded n x.bits
  · rw [ite_eq_left hg]
    rw [ite_eq_left (he.mpr hg)] at hd'
    exact join (join (join hd h9) h10) hd'
  · rw [ite_eq_right hg]
    rw [ite_eq_right (mt he.mp hg)] at hd'
    exact join (join (join hd h9) h10) hd'

#print axioms dispatch_length
#print axioms dispatch_copy
#print axioms pass_iff
#print axioms dispatch_drive
end Stage49.Bounds
