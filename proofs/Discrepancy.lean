import Visits
import Packets

/-! No hidden bit-size hypothesis on corrected or uncorrectable visits.
Use a single envelope for both tie weights and transformed targets. -/
namespace Stage49.Physical
open Stage48 Stage48.Frontier SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {n b m k P B H N v u t : ℕ} {A : Mask}

def envelope (n b : ℕ) := 49 * n^2 * 2^b

theorem transformed_bound (hn : 2 ≤ n) (hN : N ≤ 24*n) (hv : v ≤ 2^b)
    (hu : u ≤ n*N) : (1+n*N)*v + u ≤ envelope n b := by
  have hNN : n*N ≤ 24*n^2 := by nlinarith
  calc
    _ ≤ 25*n^2 * 2^b + 24*n^2 * 2^b := Nat.add_le_add (Nat.mul_le_mul
      (by nlinarith) hv) ((hu.trans hNN).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    _ = _ := by unfold envelope; ring

theorem envelope_bound (hn : 2 ≤ n) (b : ℕ) : 7*(n*envelope n b) < 2^(b+10*n) := by
  have h : n ≤ 2^n := (Nat.lt_two_pow_self).le
  calc
    _ = 343*n^3*2^b := by unfold envelope; ring
    _ < 2^9 * (2^n)^3 * 2^b :=
      Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (by decide : 343 < 2^9) (by positivity))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bounded_sum (w : ℕ → ℤ) (hw : ∀ i, (w i).natAbs ≤ B) {U : Mask}
    (hu : U.card ≤ n) : (sumWeight w U).natAbs ≤ n*B := by
  have h (S : Mask) : (sumWeight w S).natAbs ≤ S.card*B := by
    induction S using Finset.induction_on with
    | empty => simp [sumWeight]
    | @insert x S hx ih =>
      unfold sumWeight at *
      rw [sum_insert hx,card_insert_of_not_mem hx,add_mul,one_mul,add_comm (_ * B)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hw x) ih)
  exact (h U).trans (Nat.mul_le_mul_right _ hu)

theorem account_bound (s : Side) (i : Index) (hi : i ∈ s.indices)
    (hw : ∀ j, (s.w j).natAbs ≤ B) (hc : s.core.card ≤ n) (ht : s.tail.card ≤ n)
    (ho : s.other.card ≤ n) : (integer s.w i).natAbs ≤ 3*(n*B) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  obtain ⟨hb,hs⟩ := mem_product.mp hb
  obtain ⟨X,hX,hx⟩ := mem_image.mp (mem_product.mp ha).1
  obtain ⟨Y,hY,hy⟩ := mem_image.mp (mem_product.mp hb).1
  obtain ⟨Z,hZ,hz⟩ := mem_biUnion.mp hs
  have hZ' : i.2.2.1 = Z := mem_singleton.mp (mem_product.mp hz).1
  have ha' := bounded_sum _ hw ((card_le_card (mem_powerset.mp hX)).trans hc)
  have hb' := bounded_sum _ hw ((card_le_card (mem_powerset.mp hY)).trans ht)
  have hw' (j : ℕ) : (signed s.w i.2.2.2 j).natAbs ≤ B := by
    by_cases h : j ∈ i.2.2.2 <;> simp [signed,h,hw]
  have hs' := bounded_sum _ hw' ((card_le_card (mem_powersetCard.mp hZ).1).trans ho)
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
  apply lt_of_le_of_lt _ (envelope_bound hn b)
  omega

def tied (v u : Fin n → ℕ) (N : ℕ) : Fin n → ℕ := fun i => (1+n*N)*v i + u i
def query (v u : Fin n → ℕ) (N m k : ℕ) (A : Mask) (t r : ℕ) : Problem :=
  {instanceOf (tied v u N) 0 m k A with target := ((1+n*N)*t + r : ℕ)}

theorem tied_weights (v u : Fin n → ℕ) (hn : 2 ≤ n) (hN : N ≤ 24*n)
    (hv : ∀ i, v i ≤ 2^b) (hu : ∀ i, u i ≤ N) (m k P : ℕ) (A : Mask) :
    let z := instanceOf (tied v u N) P m k A
    ∀ i, (z.w i).natAbs ≤ envelope n b := by
  intro z i
  by_cases hi : i < n
  · simp only [z,instanceOf,hi,dif_pos,Int.natAbs_natCast,tied]
    exact transformed_bound hn hN (hv _) ((hu _).trans (Nat.le_mul_of_pos_left _ (by omega)))
  · simp [z,instanceOf,hi]

theorem tied_visits (v u : Fin n → ℕ) (hn : 2 ≤ n) (hN : N ≤ 24*n)
    (hv : ∀ i, v i ≤ 2^b) (hu : ∀ i, u i ≤ N) (ht : t ≤ 2^b)
    (hm : 2*m ≤ n) (ha : A ∈ exactLayer (2*m) m) (hh : 20 ≤ H)
    {r : ℕ} (hr : r ≤ n*N) (k L j : ℕ) :
    let z := query v u N m k A t r
    let R := highPrimes (2^H)
    let S := highPrimes (2^L)
    2^H * (∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L), (visits z P j p y).card) ≤
      S.card * (z.ls.cost * z.rs.cost * (3*(b+10*n)*R.card)) := by
  intro z R S
  exact visits_bound L j hh (signed_range (z:=z) (tied_weights v u hn hN hv hu m k 0 A)
    (by simpa only [z,query,Int.natAbs_natCast] using transformed_bound hn hN ht hr)
      hn (sizes (tied v u N) 0 k hm ha))

theorem tied_primary (v u : Fin n → ℕ) (hn : 2 ≤ n) (hN : N ≤ 24*n)
    (hv : ∀ i, v i ≤ 2^b) (hu : ∀ i, u i ≤ N)
    (hm : 2*m ≤ n) (hh : 20 ≤ H) (k P : ℕ) (A : Mask) :
    let z := instanceOf (tied v u N) P m k A
    let R := highPrimes (2^H)
    2^H * (R.filter (fun p => ¬Join.separate m k z.w p)).card ≤
      (2*m).choose (4*k) * (2^(4*k) * (2^(4*k) * (3*(b+10*n)*R.card))) := by
  intro z R
  apply Join.bad_primary hh
  intro X hx Y hy
  have he := tied_weights v u hn hN hv hu m k P A
  have h : (range (2*m)).card ≤ n := by rw [card_range]; exact hm
  have h1 : (sumWeight z.w X).natAbs ≤ n*envelope n b :=
    bounded_sum _ he ((card_le_card hx).trans h)
  have h2 : (sumWeight z.w Y).natAbs ≤ n*envelope n b :=
    bounded_sum _ he ((card_le_card hy).trans h)
  rw [sub_eq_add_neg]
  apply lt_of_le_of_lt _ (envelope_bound hn b)
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg]
  omega

#print axioms tied_primary
#print axioms envelope_bound
#print axioms transformed_bound
#print axioms signed_range
#print axioms tied_visits
end
end Stage49.Physical
