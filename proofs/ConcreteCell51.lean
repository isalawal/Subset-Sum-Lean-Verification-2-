import FrozenCharge51
import BankTransport51

/-! Candidate official-pin port of the actual mathematical row/visit
count from Stage49/reduction/{Rows,Visits,Discrepancy}.lean and
Stage50/algorithm/proof/Overflow50.lean. Retains signed-shift identities,
all pre-correction visits and the full dyadic shift menu. This is NOT a
physical trace theorem. No new success/probability wrapper. -/
namespace Stage51.Probability.ConcreteCell
open Finset Stage48 Stage49.Randomness BigOSpeedrun.SubsetSum
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev Mask := Finset Nat
abbrev Key := Int × Int
abbrev Draw := Nat × Nat
abbrev sumWeight := SeparationTransport.sumWeight
abbrev support := MaskTransport.support
abbrev envelope := ConcretePrefix.envelope

def signed (w : Nat → Int) (F : Mask) (i : Nat) := if i ∈ F then -w i else w i

theorem sum_modEq (S : Mask) (p : Int) (f g : Nat → Int)
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD p]) :
    (∑ i ∈ S, f i) ≡ (∑ i ∈ S, g i) [ZMOD p] := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem sum_int_mod (S : Mask) (p : Int) (w : Nat → Int) :
    (∑ i ∈ S, w i) % p = (∑ i ∈ S, w i % p) % p :=
  sum_modEq S p w (fun i => w i % p) (fun i _ => (Int.emod_emod _ _).symm)

def lift (w : ℕ → ℤ) (P : ℕ) := fun i => w i % (P:ℤ)
def key (w : ℕ → ℤ) (P : ℕ) (I : Mask) : Key := (sumWeight w I,sumWeight (lift w P) I)
def sparse (w : ℕ → ℤ) (P : ℕ) (U D : Mask) : Key :=
  (sumWeight (signed w D) U,sumWeight (signed (lift w P) D) U)

def masks (w : ℕ → ℤ) (P : ℕ) (S : Mask) := S.powerset.image (key w P)
structure Problem where
  w : ℕ → ℤ
  m : ℕ
  k : ℕ
  P : ℕ
  A : Mask
  left : Mask
  right : Mask
  target : ℤ
  carry : ℤ

def Problem.coreB (z : Problem) := MaskTransport.opposite z.m z.A

def slot (z : Problem) (t : Int) (j : Nat) : Problem :=
  {z with target := t, carry := t % z.P + (z.P: Int)*j}

def Width (z : Problem) (n : Nat) :=
  z.A.card + z.coreB.card + z.left.card + z.right.card = n

def Visit (z : Problem) (p y : ℕ) (l r : Key) :=
  y < p ∧ l.2 % (p:ℤ) = y ∧ r.2 % (p:ℤ) = (z.carry - y) % (p:ℤ) ∧
  (l+r).2 = z.carry ∧ (l+r).1 ≠ z.target

theorem lift_bound {P : ℕ} (hp : 0 < P) {w : ℕ → ℤ} {A : Mask} {a : Key}
    (ha : a ∈ masks w P A) :
    0 ≤ a.2 ∧ a.2 ≤ A.card * ((P:ℤ)-1) := by
  obtain ⟨I,hi,rfl⟩ := mem_image.mp ha
  have hp' : 0 < (P:ℤ) := by omega
  refine ⟨sum_nonneg (fun i _ => Int.emod_nonneg _ hp'.ne'),?_⟩
  have h := sum_le_card_nsmul I (lift w P) ((P:ℤ)-1) (fun i _ => by
    have he := Int.emod_lt_of_pos (w i) hp'; unfold lift; omega)
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (mem_powerset.mp hi))
    (by omega))

abbrev Shift := Mask × Mask
abbrev Code := ℤ × ℕ
abbrev Row := Key × Key × Shift
abbrev Index := Code × Code × Shift

def shifts (S : Mask) (k : ℕ) : Finset Shift :=
  (S.powersetCard k).biUnion fun U => ({U}:Finset Mask) ×ˢ U.powerset

def codes (w : ℕ → ℤ) (S : Mask) : Finset Code :=
  S.powerset.image (sumWeight w) ×ˢ range (S.card+1)
def decode (P : ℕ) (a : Code) : Key := (a.1,a.1 % (P:ℤ) + (P:ℤ)*a.2)

structure Side where
  w : ℕ → ℤ
  core : Mask
  tail : Mask
  other : Mask
  k : ℕ

def Side.rows (s : Side) (P : ℕ) : Finset Row :=
  masks s.w P s.core ×ˢ masks s.w P s.tail ×ˢ shifts s.other s.k
def Side.indices (s : Side) : Finset Index :=
  codes s.w s.core ×ˢ codes s.w s.tail ×ˢ shifts s.other s.k
def Side.cost (s : Side) : ℕ :=
  support s.w s.core * (s.core.card+1) * (support s.w s.tail * (s.tail.card+1) *
    (s.other.card.choose s.k * 2^s.k))

def raw (P : ℕ) (i : Index) : Row := (decode P i.1,decode P i.2.1,i.2.2)
def total (w : ℕ → ℤ) (P : ℕ) (a : Row) : Key :=
  a.1 + a.2.1 + sparse w P a.2.2.1 a.2.2.2
def integer (w : ℕ → ℤ) (i : Index) : ℤ :=
  i.1.1 + i.2.1.1 + sumWeight (signed w i.2.2.2) i.2.2.1

variable {P p k : ℕ} {S : Mask} {w : ℕ → ℤ} {a : Key}

theorem shifts_bound (S : Mask) (k : ℕ) :
    (shifts S k).card ≤ S.card.choose k * 2^k := by
  apply card_biUnion_le.trans
  calc
    _ = ∑ _ ∈ S.powersetCard k, 2^k := by
      apply sum_congr rfl
      intro U hu
      rw [card_product,card_singleton,one_mul,card_powerset,(mem_powersetCard.mp hu).2]
    _ ≤ _ := by rw [sum_const,smul_eq_mul,card_powersetCard]

theorem key_mod (w : ℕ → ℤ) (P : ℕ) (S : Mask) :
    (key w P S).1 ≡ (key w P S).2 [ZMOD (P:ℤ)] :=
  sum_int_mod S _ w

theorem sparse_mod (w : ℕ → ℤ) (P : ℕ) (U D : Mask) :
    (sparse w P U D).1 ≡ (sparse w P U D).2 [ZMOD (P:ℤ)] := by
  change (∑ i ∈ U, signed w D i) ≡ (∑ i ∈ U, signed (lift w P) D i) [ZMOD (P:ℤ)]
  apply sum_modEq
  intro i _
  have h : w i ≡ lift w P i [ZMOD (P:ℤ)] := (Int.emod_emod _ _).symm
  by_cases hi : i ∈ D
  · simpa [signed,hi] using h.neg
  · simpa [signed,hi] using h

theorem decode_mod (P : ℕ) (a : Code) :
    (decode P a).1 ≡ (decode P a).2 [ZMOD (P:ℤ)] :=
  ((Int.add_mul_emod_self_left _ _ _).trans (Int.emod_emod _ _)).symm

theorem raw_mod (w : ℕ → ℤ) (P : ℕ) (i : Index) :
    integer w i ≡ (total w P (raw P i)).2 [ZMOD (P:ℤ)] :=
  ((decode_mod P i.1).add (decode_mod P i.2.1)).add (sparse_mod w P i.2.2.1 i.2.2.2)

theorem has_code (hp : 0 < P) (ha : a ∈ masks w P S) :
    ∃ i ∈ codes w S, decode P i = a := by
  obtain ⟨hb,hc⟩ := lift_bound hp ha
  have hp' : 0 < (P:ℤ) := by omega
  have h0 := Int.ediv_nonneg hb hp'.le
  have hd : a.2 < ((S.card:ℤ)+1)*P := by
    rw [mul_sub,mul_one] at hc
    rw [add_mul,one_mul]
    omega
  have h1 := (Int.ediv_lt_iff_lt_mul hp').mpr hd
  obtain ⟨I,hi,rfl⟩ := mem_image.mp ha
  refine ⟨((key w P I).1,((key w P I).2 / (P:ℤ)).toNat),
    mem_product.mpr ⟨mem_image.mpr ⟨_,hi,rfl⟩,mem_range.mpr (by omega)⟩,Prod.ext rfl ?_⟩
  have hm : (key w P I).1 % (P:ℤ) = (key w P I).2 % (P:ℤ) := key_mod _ _ _
  simp only [decode,Int.toNat_of_nonneg h0,hm,Int.emod_add_mul_ediv]

theorem raw_covers (s : Side) (hp : 0 < P) : s.rows P ⊆ s.indices.image (raw P) := by
  rintro ⟨a,b,h⟩ hr
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  obtain ⟨hb,hh⟩ := mem_product.mp hb
  obtain ⟨i,hi,e⟩ := has_code hp ha
  obtain ⟨j,hj,f⟩ := has_code hp hb
  exact mem_image.mpr ⟨(i,j,h),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hh⟩⟩,
    by simp [raw,e,f]⟩

theorem cost_bound (s : Side) : s.indices.card ≤ s.cost := by
  simp only [Side.indices,Side.cost,codes,card_product,card_range,support]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (shifts_bound _ _))

theorem rows_bound (s : Side) (hp : 0 < P) : (s.rows P).card ≤ s.cost :=
  (card_le_card (raw_covers s hp)).trans (card_image_le.trans (cost_bound s))

/-- Count emitted records before any correction or dictionary reductions.
The required y for a left record is its second key mod p, and for a right
record it is the complement mod p. This lemma allows either function. -/
theorem records (s : Side) (hp : 0 < P) (p D : ℕ) (required : Row → ℤ) :
    (∑ y ∈ range D, ((s.rows P).filter
      (fun a => y < p ∧ required a % (p:ℤ) = y)).card) ≤ s.cost := by
  apply le_trans _ (rows_bound s hp)
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ s.rows P, 1 := by
      apply sum_le_sum
      intro i _
      rw [← card_filter]
      apply card_le_one.mpr
      intro a ha b hb
      exact_mod_cast ((mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2)
    _ = _ := by simp
abbrev Pair := Index × Index
def Problem.ls (z : Problem) : Side := ⟨z.w,z.A,z.left,z.coreB,z.k⟩
def Problem.rs (z : Problem) : Side := ⟨z.w,z.coreB,z.right,z.A,z.k⟩
def accounts (z : Problem) : Finset Pair := z.ls.indices ×ˢ z.rs.indices
def whole (w : ℕ → ℤ) (i : Pair) := integer w i.1 + integer w i.2

def runAt (z : Problem) (P j : ℕ) := slot {z with P:=P} z.target j
def charged (z : Problem) (P : ℕ) (i : Pair) :=
  whole z.w i ≠ z.target ∧ whole z.w i % (P:ℤ) = z.target % (P:ℤ)
def bill (z : Problem) (P : ℕ) := (accounts z).filter (charged z P)
def visits (z : Problem) (P j p y : ℕ) :=
  ((z.ls.rows P) ×ˢ (z.rs.rows P)).filter (fun a =>
    Visit (runAt z P j) p y (total z.w P a.1) (total z.w P a.2))
def pairOf (P : ℕ) (i : Pair) := (raw P i.1,raw P i.2)

variable {z : Problem} {P H L j p y B : ℕ}

theorem charge {i : Pair} (h : Visit (runAt z P j) p y
    (total z.w P (raw P i.1)) (total z.w P (raw P i.2))) : charged z P i := by
  obtain ⟨_,_,_,hb,he⟩ := h
  refine ⟨he,?_⟩
  have hh : whole z.w i % (P:ℤ) =
      (total z.w P (raw P i.1) + total z.w P (raw P i.2)).2 % (P:ℤ) :=
    (raw_mod z.w P i.1).add (raw_mod z.w P i.2)
  rw [hh,hb]
  exact (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_emod _ _)

theorem visits_le (z : Problem) (hp : 0 < P) (j p y : ℕ) :
    (visits z P j p y).card ≤
      ((bill z P).filter (fun i => (total z.w P (raw P i.1)).2 % (p:ℤ) = y)).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := pairOf P))
  rintro ⟨a,b⟩ h
  obtain ⟨hr,hv⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  obtain ⟨i,hi,ha⟩ := mem_image.mp (raw_covers _ hp ha)
  obtain ⟨k,hk,hb⟩ := mem_image.mp (raw_covers _ hp hb)
  change raw P i = a at ha
  change raw P k = b at hb
  subst a b
  exact mem_image.mpr ⟨(i,k),mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk⟩,charge hv⟩,hv.2.1⟩,rfl⟩

theorem per_prime (z : Problem) (hp : 0 < P) (j p D : ℕ) :
    (∑ y ∈ range D, (visits z P j p y).card) ≤ (bill z P).card := by
  apply (sum_le_sum (fun y _ => visits_le z hp j p y)).trans
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ bill z P, 1 := by
      apply sum_le_sum
      intro i _
      rw [← card_filter]
      apply card_le_one.mpr
      intro a ha b hb
      exact_mod_cast ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    _ = _ := by simp

theorem bills (hh : 20 ≤ H)
    (hs : ∀ i ∈ accounts z, (whole z.w i - z.target).natAbs < 2^B) :
    let R := highPrimes (2^H)
    2^H * (∑ P ∈ R, (bill z P).card) ≤
      z.ls.cost * z.rs.cost * (3*B*R.card) := by
  intro R
  unfold bill
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  have hc : (accounts z).card ≤ z.ls.cost * z.rs.cost := by
    rw [accounts,card_product]
    exact Nat.mul_le_mul (cost_bound _) (cost_bound _)
  calc
    _ ≤ ∑ _ ∈ accounts z, 3*B*R.card := by
      apply sum_le_sum
      intro i hi
      rw [← card_filter]
      by_cases he : whole z.w i = z.target
      · simp [charged,he]
      apply le_trans _ (SeparationTransport.dyadic_collision (L:=H) (B:=B) hh _ _ he (hs i hi))
      exact Nat.mul_le_mul_left _ (card_le_card (fun P hP =>
        mem_filter.mpr ⟨(mem_filter.mp hP).1,(mem_filter.mp hP).2.2⟩))
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

/-- Divide by #primary × #secondary × 2·2^L to obtain the unconditional
work expectation for one carry and one trial. Both uncorrectable visits
and repeated discoveries are included. -/
theorem visits_bound (L j : ℕ) (hh : 20 ≤ H)
    (hs : ∀ i ∈ accounts z, (whole z.w i - z.target).natAbs < 2^B) :
    let R := highPrimes (2^H)
    let S := highPrimes (2^L)
    2^H * (∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L), (visits z P j p y).card) ≤
      S.card * (z.ls.cost * z.rs.cost * (3*B*R.card)) := by
  intro R S
  rw [sum_comm]
  apply le_trans _ (Nat.mul_le_mul_left S.card (bills hh hs))
  rw [← mul_left_comm,← smul_eq_mul S.card,← sum_const (s:=S)]
  refine Nat.mul_le_mul_left _ (sum_le_sum ?_)
  exact fun p _ => sum_le_sum (fun P hP => per_prime z (mem_high.mp hP).1.pos j p _)
theorem account_bound (s : Side) (i : Index) (hi : i ∈ s.indices)
    (hw : ∀ j, (s.w j).natAbs ≤ B) (hc : s.core.card ≤ n) (ht : s.tail.card ≤ n)
    (ho : s.other.card ≤ n) : (integer s.w i).natAbs ≤ 3*(n*B) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  obtain ⟨hb,hs⟩ := mem_product.mp hb
  obtain ⟨X,hX,hx⟩ := mem_image.mp (mem_product.mp ha).1
  obtain ⟨Y,hY,hy⟩ := mem_image.mp (mem_product.mp hb).1
  obtain ⟨Z,hZ,hz⟩ := mem_biUnion.mp hs
  have hZ' : i.2.2.1 = Z := mem_singleton.mp (mem_product.mp hz).1
  have ha' := ConcretePrefix.bounded_sum _ hw X ((card_le_card (mem_powerset.mp hX)).trans hc)
  have hb' := ConcretePrefix.bounded_sum _ hw Y ((card_le_card (mem_powerset.mp hY)).trans ht)
  have hw' (j : ℕ) : (signed s.w i.2.2.2 j).natAbs ≤ B := by
    by_cases h : j ∈ i.2.2.2 <;> simp [signed,h,hw]
  have hs' := ConcretePrefix.bounded_sum _ hw' Z ((card_le_card (mem_powersetCard.mp hZ).1).trans ho)
  unfold integer
  rw [← hx,← hy,hZ']
  exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add ha' hb')) hs').trans (by omega))

theorem signed_range {z : Problem} (hw : ∀ i, (z.w i).natAbs ≤ envelope n b)
    (ht : z.target.natAbs ≤ envelope n b) (hn : 2 ≤ n) (hz : Width z n)
    (i : Pair) (hi : i ∈ accounts z) : (whole z.w i - z.target).natAbs < 2^(b+10*n) := by
  unfold Width at hz
  have h1 : (integer z.w i.1).natAbs ≤ 3*(n*envelope n b) :=
    account_bound z.ls i.1 (mem_product.mp hi).1 hw
      (by simp only [Problem.ls]; omega) (by simp only [Problem.ls]; omega)
      (by simp only [Problem.ls]; omega)
  have h2 : (integer z.w i.2).natAbs ≤ 3*(n*envelope n b) :=
    account_bound z.rs i.2 (mem_product.mp hi).2 hw
      (by simp only [Problem.rs]; omega) (by simp only [Problem.rs]; omega)
      (by simp only [Problem.rs]; omega)
  have h3 := ht.trans (Nat.le_mul_of_pos_left _ (show 0 < n by omega))
  unfold whole
  rw [sub_eq_add_neg]
  have h4 := Int.natAbs_add_le (integer z.w i.1) (integer z.w i.2)
  have h5 := Int.natAbs_add_le (integer z.w i.1 + integer z.w i.2) (-z.target)
  rw [Int.natAbs_neg] at h5
  have htotal : (integer z.w i.1 + integer z.w i.2 + -z.target).natAbs ≤ 7*(n*envelope n b) := by
    omega
  exact htotal.trans_lt (ConcretePrefix.envelope_bound hn b)


variable {T C Q : Nat}

def emitted (s : Side) (P : ℕ) (req : Row → ℤ) (d : Draw) :=
  ((s.rows P).filter fun a => d.2 < d.1 ∧ req a % (d.1:ℤ) = d.2).card

def rows (z : Problem) (P j : ℕ) (d : Draw) :=
  emitted z.ls P (fun a => (total z.w P a).2) d +
  emitted z.rs P (fun a => (runAt z P j).carry - (total z.w P a).2) d

def variableCost (z : Problem) (t : Fin T → ℤ) (P : ℕ) (c : Fin T × Fin C) (d : Draw) :=
  let u := {z with target := t c.1}
  rows u P c.2 d + (visits u P c.2 d.1 d.2).card

def factor (H B : ℕ) (z : Problem) :=
  2^H * (z.ls.cost + z.rs.cost) + z.ls.cost*z.rs.cost*(3*B)

theorem rows_le (z : Problem) {P : ℕ} (j p L : ℕ) (hp : 0 < P) :
    (∑ y ∈ range (2*2^L), rows z P j (p,y)) ≤ z.ls.cost + z.rs.cost := by
  simp only [rows,sum_add_distrib]
  exact Nat.add_le_add (records z.ls hp p _ _) (records z.rs hp p _ _)

theorem single (L j : ℕ) (hh : 20 ≤ H)
    (hs : ∀ i ∈ accounts z, (whole z.w i - z.target).natAbs < 2^B) :
    let R := highPrimes (2^H)
    let S := highPrimes (2^L)
    2^H*(∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L),
      (rows z P j (p,y)+(visits z P j p y).card)) ≤ S.card*(R.card*factor H B z) := by
  intro R S
  have row : (∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L), rows z P j (p,y)) ≤
      ∑ _ ∈ R, ∑ _ ∈ S, (z.ls.cost+z.rs.cost) :=
    sum_le_sum fun P hP => sum_le_sum fun p _ =>
      rows_le z j p L (mem_high.mp hP).1.pos
  simp only [sum_const,smul_eq_mul] at row
  simp only [sum_add_distrib,mul_add]
  refine (Nat.add_le_add (Nat.mul_le_mul_left (2^H) row)
    (visits_bound L j hh hs)).trans_eq ?_
  unfold factor R S
  ring


/-- Actual slot target and carry order, with an independent repetitions
coordinate. The value of the repetitions coordinate has no effect on
its potential record/visit cost. -/
def query {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (t : Fin (targets n)) : Problem :=
  { w := ConcretePrefix.weights x u,
    m := Stage49.RAM.middle n,
    k := 5981*Stage49.RAM.middle n/2000000,
    P := 0,
    A := MaskTransport.maskOf a,
    left := FrozenCharge.leftTail n,
    right := FrozenCharge.rightTail n,
    target := (targets n*x.t+t.val : Nat),
    carry := 0 }

theorem target_input_bound {n : Nat} (x : Instance n) : x.t ≤ 2^x.bits := by
  have step (ls : List Nat) (t : Nat) : t ≤ ls.foldl max t := by
    induction ls generalizing t with
    | nil => simp
    | cons y ys ih =>
      simpa only [List.foldl_cons] using Nat.le_trans (Nat.le_max_left t y) (ih _)
  exact Nat.le_trans (step _ _) (Nat.le_of_lt (Nat.lt_log2_self (n:=x.maxValue)))

theorem query_width {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (ha : ConcretePrefix.cutGood x u a=true) (t : Fin (targets n)) :
    Width (query x u a t) n := by
  obtain ⟨hl,hc,_⟩ := of_decide_eq_true ha
  let m := Stage49.RAM.middle n
  have hA : MaskTransport.maskOf a ∈ MaskTransport.exactLayer (2*m) m := by
    apply mem_powersetCard.mpr
    exact ⟨by simpa only [hl] using MaskTransport.mask_range a,
      (MaskTransport.mask_card a).trans hc⟩
  have hB := MaskTransport.opposite_mem m hA
  have hAc := (mem_powersetCard.mp hA).2
  have hBc := (mem_powersetCard.mp hB).2
  unfold Width query Problem.coreB FrozenCharge.leftTail FrozenCharge.rightTail
  simp only [Nat.card_Ico]
  change (MaskTransport.maskOf a).card +
    (MaskTransport.opposite m (MaskTransport.maskOf a)).card +
    (n/2+m-2*m) + (n-(n/2+m)) = n
  rw [hAc,hBc]
  have hm : m ≤ n/2 := by unfold m Stage49.RAM.middle; omega
  omega

theorem query_target_bound {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (a : List Bool) (t : Fin (targets n)) :
    (query x u a t).target.natAbs≤envelope n x.bits := by
  have ht : t.val≤n*2^tieLog n := by
    have h := t.isLt
    unfold targets at h
    omega
  change targets n*x.t+t.val≤envelope n x.bits
  unfold targets
  exact ConcretePrefix.transformed_bound (by omega) (tie_range (by omega : 1≤n)).2.1.le
    (target_input_bound x) ht

def canonicalCost {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (P : Nat) (t : Fin (targets n)) (c : Fin (n+1)) (d : Draw) :=
  rows (query x u a t) P c.val d +
    (visits (query x u a t) P c.val d.1 d.2).card

theorem canonical_cell {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (hu : ConcretePrefix.tieGood x u=true)
    (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true)
    (t : Fin (targets n)) (c : Fin (n+1)) :
    2^primary n*(∑ P∈highPrimes (2^primary n),
      ∑ p∈highPrimes (2^secondary n),∑ y∈range (2*2^secondary n),
      canonicalCost x u a P t c (p,y)) ≤
      (highPrimes (2^secondary n)).card*
        ((highPrimes (2^primary n)).card*FrozenCharge.canonicalFactor x u a) := by
  have hH : 20≤primary n := (frozen_primes (by omega : 1024≤n)).1
  have hs : ∀ i∈accounts (query x u a t),
      (whole (query x u a t).w i-(query x u a t).target).natAbs < 2^(x.bits+10*n) := by
    intro i hi
    exact signed_range (ConcretePrefix.weights_bound x hn u hu)
      (query_target_bound x hn u a t) (by omega) (query_width x u a ha t) i hi
  exact single (z:=query x u a t) (H:=primary n) (B:=x.bits+10*n)
    (secondary n) c.val hH hs

/-- Flat physical list index, not a new random experiment. Only the
repetition coordinate is ignored by potential cost, never by draws. -/
def flatCost {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (P : Nat) (i : Fin (rowTrials n (ConcretePrefix.reps x u a))) (d : Draw) : Nat :=
  let v := (BankTransport.flatIndex (targets n) (n+1) (n^12*ConcretePrefix.reps x u a)).symm i
  canonicalCost x u a P v.1.1 v.1.2 d

theorem flat_cell {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (hu : ConcretePrefix.tieGood x u=true)
    (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true)
    (i : Fin (rowTrials n (ConcretePrefix.reps x u a))) :
    2^primary n*(∑ P∈highPrimes (2^primary n),
      ∑ p∈highPrimes (2^secondary n),∑ y∈range (2*2^secondary n),
      flatCost x u a P i (p,y)) ≤
      (highPrimes (2^secondary n)).card*
        ((highPrimes (2^primary n)).card*FrozenCharge.canonicalFactor x u a) := by
  unfold flatCost
  exact canonical_cell x hn u hu a ha _ _

def rowCost {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (q P : Nat) (i : Fin q) (d : Draw) : Nat :=
  if h : q = rowTrials n (ConcretePrefix.reps x u a) then
    flatCost x u a P (Fin.cast h i) d else 0

theorem row_cost_cell {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (hu : ConcretePrefix.tieGood x u=true)
    (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true)
    (direct : List Nat → List Bool → Bool) (q : Nat)
    (hroute : ConcretePrefix.actualRoute x direct u a=.inr q) (i : Fin q) :
    2^primary n*(∑ P∈highPrimes (2^primary n),
      ∑ p∈highPrimes (2^secondary n),∑ y∈range (2*2^secondary n),
      rowCost x u a q P i (p,y)) ≤
      (highPrimes (2^secondary n)).card*
        ((highPrimes (2^primary n)).card*FrozenCharge.canonicalFactor x u a) := by
  have hq : q = rowTrials n (ConcretePrefix.reps x u a) := by
    unfold ConcretePrefix.actualRoute at hroute
    split at hroute
    · contradiction
    · exact (Sum.inr.inj hroute).symm
  subst q
  simpa [rowCost] using flat_cell x hn u hu a ha i

#print axioms row_cost_cell
#print axioms raw_mod
#print axioms has_code
#print axioms raw_covers
#print axioms records
#print axioms visits_bound
#print axioms signed_range
#print axioms canonical_cell
#print axioms flat_cell
end
end Stage51.Probability.ConcreteCell
