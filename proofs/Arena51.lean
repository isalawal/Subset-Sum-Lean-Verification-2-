import Ordinary51

/-! Gate A: derive ordinary-bank address room from the actual guarded
tie-encoded input and gathered arrays, without an arena-size oracle. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem rawTotal_le_bound (f : Nat → Nat) (k C : Nat)
    (h : ∀ j, j < k → f j ≤ C) : rawTotal f k ≤ k*C := by
  induction k with
  | zero => simp [rawTotal]
  | succ k ih =>
    have hk := ih (fun j hj => h j (by omega))
    have hl := h k (by omega)
    rw [rawTotal, Nat.succ_mul]
    exact Nat.add_le_add hk hl

theorem ordinary_scale_bound {n N : Nat} (hn : 1 ≤ n)
    (hc : Stage49.Ties.Ceiling n N) : Stage49.Ties.scale n N ≤ 25*n^2 := by
  have hh := Nat.mul_le_mul_left n hc.2.1
  unfold Stage49.Ties.scale
  rw [Nat.mul_left_comm n 24] at hh
  have hp : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  rw [Nat.pow_two]
  omega

theorem ordinary_tied_bound {n N w : Nat} (x : Instance n) (ρ : Mem w)
    (r i : Nat) (hn : 1 ≤ n) (hc : Stage49.Ties.Ceiling n N) :
    Stage49.Ties.transformed x ρ r N i ≤ 2^x.bits*(49*n^2) := by
  have hT := ordinary_scale_bound hn hc
  have hnn : n ≤ n^2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n) hn (by decide : 1 ≤ 2)
  have hN : N ≤ 24*n^2 := by have := hc.2.1; omega
  have hnN : 0 < N := by have := hc.1; omega
  have ht : Stage49.Ties.tie ρ r N i ≤ N := by
    unfold Stage49.Ties.tie
    have := Nat.mod_lt ((ρ (r+i)).toNat) hnN
    omega
  have hm : 24*n^2 ≤ 2^x.bits*(24*n^2) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (24*n^2) (show 1 ≤ 2^x.bits from Nat.one_le_two_pow)
  unfold Stage49.Ties.transformed
  calc
    _ ≤ 2^x.bits*(25*n^2)+2^x.bits*(24*n^2) :=
      Nat.add_le_add (Nat.mul_le_mul (weight_bound x i) hT) (Nat.le_trans ht (Nat.le_trans hN hm))
    _ = _ := by rw [← Nat.mul_add]; congr 1 <;> omega

/-- The arena ceiling uses only the actual raw-array coordinate bound.
Both the packed universe and the absolute first bank address fit the
existing official_two_bank_room theorem. -/
theorem ordinary_arena_room {n b N : Nat} (hg : Stage49.Bounds.guarded n b)
    (hb : 1 ≤ b) (hc : Stage49.Ties.Ceiling n N) (f : Nat → Nat)
    (hf : ∀ j, j < 2*Stage49.RAM.middle n → f j ≤ 2^b*(49*n^2)) :
    let d := Stage49.RAM.middle n
    let A := gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)
    let H := 1+rawTotal f (2*d)
    allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n b := by
  dsimp only
  let d := Stage49.RAM.middle n
  let A := gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)
  let H := 1+rawTotal f (2*d)
  have hn := hg.1
  have hsmall : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 2^256) hn
  have hd : 2*d ≤ n := Stage49.RAM.middle_le
  have hT := ordinary_scale_bound (by omega : 1 ≤ n) hc
  have cub : 2^19*n^3 ≤ Stage49.Bounds.ticks n := by
    have hp : n^3 ≤ n^1000 := Nat.pow_le_pow_right (by omega) (by decide)
    have hw : 1 ≤ (n+b+2)^39 := Nat.pow_pos (by omega)
    have ho : 2^19 ≤ 2^(Stage49.Bounds.symmetric n + 1000*Stage48.Bounds.overhead n + 1000) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hp
      (Nat.le_mul_of_pos_right _ hw)) ho) (Stage49.Bounds.clock_capacity hg)
  have tick : Stage49.Bounds.ticks n ≤ 2^n := by
    unfold Stage49.Bounds.ticks
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : n ≤ n^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n) (by omega) (by decide : 1 ≤ 3)
  have ht := Nat.mul_le_mul_left (38*n) hT
  have he : 38*n*(25*n^2) = 950*n^3 := by
    rw [show n^3=n^2*n from Nat.pow_succ _ 2,show 950=38*25 from rfl]
    ac_rfl
  rw [he] at ht
  have hF : A+4*d ≤ 1082*n^3 := by
    unfold A gatherBase Stage49.Ties.dest
    omega
  have hfexp : A+4*d ≤ 2^(4*(n+b)) := by
    calc
      _ ≤ 1082*n^3 := hF
      _ ≤ 2^19*n^3 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ Stage49.Bounds.ticks n := cub
      _ ≤ 2^n := tick
      _ ≤ 2^(4*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  let X := 2^b*n^3
  have hX : 1 ≤ X := Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by omega))
  have hR : rawTotal f (2*d) ≤ 49*X := by
    calc
      _ ≤ (2*d)*(2^b*(49*n^2)) := rawTotal_le_bound f (2*d) _ hf
      _ ≤ n*(2^b*(49*n^2)) := Nat.mul_le_mul_right _ hd
      _ = 49*X := by unfold X; rw [Nat.pow_succ n 2]; ac_rfl
  have h100 : 100*n^3 ≤ 2^n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 100 ≤ 2^19)) (Nat.le_trans cub tick)
  have h2H : 2*H ≤ 2^(n+b) := by
    calc
      _ ≤ 100*X := by unfold H; omega
      _ = (100*n^3)*2^b := by unfold X; ac_rfl
      _ ≤ 2^n*2^b := Nat.mul_le_mul_right _ h100
      _ = _ := (Nat.pow_add 2 n b).symm
  have hU : «universe» H ≤ 2^(2*(n+b)) := by
    unfold «universe»
    calc
      _ ≤ 2^(n+b)*2^(n+b) := Nat.mul_le_mul h2H h2H
      _ = _ := by rw [← Nat.pow_add]; congr 1 <;> omega
  change allocEnd (A+4*d) d d («universe» H) («universe» H) < _
  unfold allocEnd
  exact official_two_bank_room hsmall hb hfexp (by omega) (by omega) hU hU

theorem pairFlags_bounded {w : Nat} (m : Mem w) (I C : Nat) (bs : List Bool)
    (h : ∀ i, i < bs.length → (m (I+i)).toNat ≤ C) :
    ∀ v ∈ pairFlags m I bs, v.2.toNat ≤ C := by
  induction bs generalizing I with
  | nil => intro v hv; simp [pairFlags] at hv
  | cons b bs ih =>
    intro v hv
    rw [pairFlags] at hv
    rcases List.mem_cons.mp hv with he|ht
    · rw [he]
      simpa only [Nat.add_zero] using h 0 (by simp)
    · apply ih (I+1) ?_ v ht
      intro j hj
      have hh := h (j+1) (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hh

theorem selectCore_bounded {w : Nat} (b : Bool) (xs : List (Bool × BitVec w)) (C : Nat)
    (h : ∀ v ∈ xs, v.2.toNat ≤ C) :
    ∀ v ∈ selectCore b xs, v.toNat ≤ C := by
  induction xs with
  | nil => intro v hv; simp [selectCore] at hv
  | cons a xs ih =>
    obtain ⟨c,z⟩ := a
    have hh : ∀ v ∈ xs, v.2.toNat ≤ C := fun v hv => h v (by simp [hv])
    intro v hv
    by_cases hc : c = b
    · simp only [selectCore,if_pos hc] at hv
      rcases List.mem_cons.mp hv with he|ht
      · subst v
        exact h (c,z) (by simp)
      · exact ih hh v ht
    · simp only [selectCore,if_neg hc] at hv
      exact ih hh v hv

theorem arr_bounded {w A C : Nat} {m : Mem w} {L : List (BitVec w)}
    (ar : Stage51.Enum.Arr m A L) (h : ∀ v ∈ L, v.toNat ≤ C)
    (j : Nat) (hj : j < L.length) : (m (A+j)).toNat ≤ C := by
  have hv : L[j]? = some L[j] := by simp [hj]
  rw [ar j _ hv]
  exact h _ (by apply List.getElem_mem)

/-- Apply the arena theorem to the actual arrays returned by ready_gather_trace.
No extra weight bound, or hypothesis about unused cells, is assumed. -/
theorem ready_ordinary_room {n N : Nat} {x : Instance n}
    {z initial ρ : Mem (wordLength n x.bits)}
    (hg : Stage49.Bounds.guarded n x.bits)
    (h : Stage49.RAM.Ready x ρ initial 0 N z) :
    let d := Stage49.RAM.middle n
    let A := gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)
    let xs := pairFlags z (Stage49.Ties.dest n) (Stage49.Randomness.splitMask ρ (2*d) d n)
    ∀ u, Stage51.Enum.Arr u A (selectCore true xs) →
      Stage51.Enum.Arr u (A+d) (selectCore false xs) →
      (selectCore true xs).length = d → (selectCore false xs).length = d →
      let H := 1+rawTotal (fun j => (u (A+j)).toNat) (2*d)
      allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n x.bits := by
  dsimp only
  intro u ar1 ar2 hl hr
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let A := gatherBase I n (Stage49.Ties.scale n N)
  let bs := Stage49.Randomness.splitMask ρ (2*d) d n
  let xs := pairFlags z I bs
  let C := 2^x.bits*(49*n^2)
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have hn : 1 ≤ n := by have := hg.1; omega
  have hd : 2*d ≤ n := Stage49.RAM.middle_le
  have hlen : bs.length = 2*d := by simpa only [bs,d,Nat.zero_add] using h.length
  have hz (j : Nat) (hj : j < bs.length) : (z (I+j)).toNat ≤ C := by
    change (z (Stage49.Ties.dest n+j)).toNat ≤ C
    rw [h.tied j (by omega)]
    exact ordinary_tied_bound x ρ 0 j hn h.ceiling
  have hx : ∀ v ∈ xs, v.2.toNat ≤ C := pairFlags_bounded z I C bs hz
  have ha : ∀ v ∈ selectCore true xs, v.toNat ≤ C := selectCore_bounded true xs C hx
  have hb' : ∀ v ∈ selectCore false xs, v.toNat ≤ C := selectCore_bounded false xs C hx
  have hf (j : Nat) (hj : j < 2*d) : (u (A+j)).toNat ≤ C := by
    by_cases hj' : j < d
    · exact arr_bounded ar1 ha j (by rw [hl]; exact hj')
    · have hh := arr_bounded ar2 hb' (j-d) (by rw [hr]; omega)
      rwa [show A+d+(j-d)=A+j by omega] at hh
  exact ordinary_arena_room hg hb h.ceiling (fun j => (u (A+j)).toNat) hf

#print axioms rawTotal_le_bound
#print axioms ordinary_scale_bound
#print axioms ordinary_tied_bound
#print axioms ordinary_arena_room
#print axioms pairFlags_bounded
#print axioms selectCore_bounded
#print axioms arr_bounded
#print axioms ready_ordinary_room
end Stage51.Composition
