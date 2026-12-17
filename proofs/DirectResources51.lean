import DirectBoundary51
import RawBudget51
import Mathlib.Tactic

/-! Source candidate for the arithmetic fields of Agent 1's existing
`direct_found_from_route_state51`, at RAM pin 61a8d08192222944cd3782e31e6ad06f1bfeb657.
No new Found/Success wrapper. Only actual resource inequalities.
The gathered-core cardinality correspondence is separately documented;
this file does not pretend to prove physical placement or table equality. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum Stage49.Randomness
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem poly_cube_room51 {n : Nat} (hn : 2^256 ≤ n) :
    2048*n^3 ≤ 2^n := by
  have hh := Stage51.Probability.LossBudget.huge hn
  have h := Nat.pow_le_pow_left (Stage51.Probability.LossBudget.growth hn) 3
  rw [←pow_mul] at h
  calc
    _ ≤ 2048 * 2^((n/1000000000000)*3) := Nat.mul_le_mul_left _ h
    _ = 2^(11+(n/1000000000000)*3) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The bound of opening_route_outputs PLUS the exact direct continuation
    bound in Agent 1's latest theorem fits the unchanged clock. -/
theorem direct_route_clock51 {n j : Nat} (hn : 2^256 ≤ n)
    (hj : j ≤ 57*n+34+19+24*Stage49.RAM.middle n+
        48*2^Stage49.RAM.middle n+34*Stage49.RAM.middle n+78+80) :
    let C := 2^digits n
    j+13+2*(n*(20*C+27)+10)+6+10+20*C+8<Stage49.Bounds.ticks n := by
  dsimp only
  let C := 2^digits n
  let d := Stage49.RAM.middle n
  have hn' := Stage51.Probability.LossBudget.huge hn
  have hd : 2*d≤n := by unfold d Stage49.RAM.middle; omega
  have hD : d≤digits n := by unfold d Stage49.RAM.middle digits; omega
  have hc : 1≤C := Nat.one_le_two_pow
  have hdC : 2^d≤C := Nat.pow_le_pow_right (by decide) hD
  have hC : 256*n*C ≤ 2^(8+n/1000000000000+digits n) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right C (Nat.mul_le_mul_left 256 (Stage51.Probability.LossBudget.growth hn))
  have he : 8+n/1000000000000+digits n < 1213*n/2490 := by
    unfold digits
    omega
  have hfinal : 256*n*C<Stage49.Bounds.ticks n :=
    hC.trans_lt (Nat.pow_lt_pow_right (by decide) he)
  change j+13+2*(n*(20*C+27)+10)+6+10+20*C+8 < _
  change j≤57*n+34+19+24*d+48*2^d+34*d+78+80 at hj
  have hj' : j≤86*n+48*C+211 := by omega
  have hnC : n≤n*C := by simpa using Nat.mul_le_mul_left n hc
  have h1024 : 1024*C≤n*C := Nat.mul_le_mul_right C (by omega)
  have hlarge : 1024≤n*C := by omega
  apply lt_of_le_of_lt _ hfinal
  calc
    _ = j+40*(n*C)+54*n+20*C+57 := by ring
    _ ≤ 40*(n*C)+68*C+140*n+268 := by omega
    _ ≤ 256*(n*C) := by omega
    _ = _ := by ring

/-- Every selected prefix support fits the original core-support bound
    multiplied by at most one factor two for each newly selected item. -/
private theorem direct_width_extend51 (n d side : Nat) (a flag : Nat → Nat)
    (i k : Nat) :
    Stage48.width (directWeights51 n d side a flag i) ≤
      Stage48.width (directWeights51 n d side a flag (i+k)) ∧
    Stage48.width (directWeights51 n d side a flag (i+k)) ≤
      2^k*Stage48.width (directWeights51 n d side a flag i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,directWeights51]
    split
    · have h := Stage48.grow_width (a (i+k)) (directWeights51 n d side a flag (i+k))
      refine ⟨ih.1.trans h.1,h.2.trans ?_⟩
      rw [pow_succ, mul_comm (2^k) 2, mul_assoc]
      exact Nat.mul_le_mul_left 2 ih.2
    · exact ⟨ih.1,ih.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

private theorem direct_width_mono51 (n d side : Nat) (a flag : Nat → Nat)
    {i k : Nat} (h : i≤k) :
    Stage48.width (directWeights51 n d side a flag i)≤
      Stage48.width (directWeights51 n d side a flag k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (direct_width_extend51 n d side a flag i j).1

private theorem direct_no_pick51 (n d side : Nat) (a flag : Nat → Nat)
    (i k : Nat) (h : ∀ j : Nat, i ≤ j → j < (i + k) → ¬ directPick51 n d side flag j) :
    directWeights51 n d side a flag (i+k)=directWeights51 n d side a flag i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,directWeights51,if_neg (h (i+k) (by omega) (by omega))]
    exact ih (fun j hj he => h j hj (by omega))

/-- Precisely the prefixCap arithmetic implication for the selected physical
    half. s is the maximum of the actual two gathered-core support sizes;
    the equality to those routed list lengths must be supplied from the
    gathered-core support correspondence, not from a support oracle. -/
theorem direct_prefix_cap51 {n d s : Nat} (a flag : Nat → Nat)
    (hd : 2*d≤n) (hroute : directCriterion n d s)
    (hcore : ∀ side, side≤1 →
      Stage48.width (directWeights51 n d side a flag (2*d))≤s) :
    ∀ side, side≤1 → ∀ k, k≤n →
      Stage48.width (directWeights51 n d side a flag k)≤2^digits n := by
  let pivot := n/2+d
  have hp : 2*d≤pivot ∧ pivot≤n := by unfold pivot; omega
  have finish (side : Nat) (hs : side≤1) :
      Stage48.width (directWeights51 n d side a flag n)≤s*2^((n+1)/2-d) := by
    by_cases h0 : side=0
    · subst side
      have e : pivot+(n-pivot)=n := Nat.add_sub_of_le hp.2
      have h' := direct_no_pick51 n d 0 a flag pivot (n-pivot) (fun j hj _ => by
        unfold pivot at hj
        unfold directPick51
        rw [if_neg (by omega),if_neg (by omega)]
        omega)
      rw [e] at h'
      rw [h']
      have ex := (direct_width_extend51 n d 0 a flag (2*d) (pivot-2*d)).2
      rw [Nat.add_sub_of_le hp.1] at ex
      exact ex.trans (by
        rw [mul_comm s]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by unfold pivot; omega)) (hcore 0 (by decide)))
    · have h1 : side=1 := by omega
      subst side
      have he := direct_no_pick51 n d 1 a flag (2*d) (pivot-2*d) (fun j hj hk => by
        unfold pivot at hk
        unfold directPick51
        rw [if_neg (by omega),if_pos (by omega)]
        omega)
      rw [Nat.add_sub_of_le hp.1] at he
      have ex := (direct_width_extend51 n d 1 a flag pivot (n-pivot)).2
      rw [Nat.add_sub_of_le hp.2,he] at ex
      exact ex.trans (by
        rw [mul_comm s]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by unfold pivot; omega)) (hcore 1 (by decide)))
  intro side hs k hk
  exact (direct_width_mono51 n d side a flag hk).trans ((finish side hs).trans hroute)

private theorem direct_value_le51 (n d side : Nat) (a flag : Nat → Nat) (E : Nat)
    (ha : ∀ i, a i≤E) (k v : Nat)
    (hv : v∈Stage48.supp (directWeights51 n d side a flag k)) : v≤k*E := by
  induction k generalizing v with
  | zero => simpa [directWeights51,Stage48.supp] using hv
  | succ k ih =>
    rw [directWeights51] at hv
    split at hv
    · rcases (Stage48.step _ _ _).mp hv with h|⟨u,hu,he⟩
      · have h' := ih v h; rw [Nat.succ_mul]; omega
      · have h' := ih u hu
        have ha' := ha k
        rw [Nat.succ_mul]; omega
    · have h' := ih v hv
      rw [Nat.succ_mul]; omega

/-- Exact no-wrap inequalities on Agent 1's actual transformed input. -/
theorem direct_sum_pair_room51 {n N : Nat} (x : Instance n)
    (ρ : Stage49.Machine.Memory x) (hn : 2^256≤n)
    (hN : Stage49.Ties.Ceiling n N) (flag : Nat → Nat) :
    let a := Stage49.Ties.transformed x ρ 0 N
    let d := Stage49.RAM.middle n
    (∀ side, side≤1 → ∀ k, k<n → ∀ v∈Stage48.supp (directWeights51 n d side a flag k),
      v+a k<2^wordLength n x.bits) ∧
    (∀ v∈Stage48.supp (directWeights51 n d 0 a flag n),
      ∀ u∈Stage48.supp (directWeights51 n d 1 a flag n),
        v+u<2^wordLength n x.bits) := by
  dsimp only
  let a := Stage49.Ties.transformed x ρ 0 N
  let E := 2^x.bits*(49*n^2)
  have hn' := Stage51.Probability.LossBudget.huge hn
  have ha (i : Nat) : a i≤E := ordinary_tied_bound x ρ 0 i (by omega) hN
  have hsmall : 2*n*E ≤ 2^(n+x.bits) := by
    rw [pow_add]
    calc
      _ = (98*n^3)*2^x.bits := by unfold E; ring
      _ ≤ (2048*n^3)*2^x.bits := by gcongr <;> omega
      _ ≤ _ := Nat.mul_le_mul_right _ (poly_cube_room51 hn)
  have hroom : 2*n*E<2^wordLength n x.bits :=
    hsmall.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega))
  constructor
  · intro side _ k hk v hv
    have h := direct_value_le51 n (Stage49.RAM.middle n) side a flag E ha k v hv
    have h' := Nat.mul_le_mul_right E (show k+1≤2*n by omega)
    rw [Nat.add_mul,Nat.one_mul] at h'
    exact lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add h (ha k)) h') hroom
  · intro v hv u hu
    have h := direct_value_le51 n (Stage49.RAM.middle n) 0 a flag E ha n v hv
    have h' := direct_value_le51 n (Stage49.RAM.middle n) 1 a flag E ha n u hu
    have hsum : v+u≤n*E+n*E := Nat.add_le_add h h'
    exact lt_of_le_of_lt (hsum.trans_eq (by ring)) hroom

/-- The exact target endpoint fits the official word. -/
theorem direct_target_room51 {n N : Nat} (x : Instance n) (hn : 2^256≤n)
    (hN : Stage49.Ties.Ceiling n N) :
    Stage49.Ties.scale n N*(x.t+1)<2^wordLength n x.bits := by
  have hbig := Stage51.Probability.LossBudget.huge hn
  have ht : x.t≤2^x.bits := by
    have step (ls : List Nat) (t : Nat) : t≤ls.foldl max t := by
      induction ls generalizing t with
      | nil => simp
      | cons y ys ih =>
        simpa only [List.foldl_cons] using Nat.le_trans (Nat.le_max_left t y) (ih _)
    exact (step _ _).trans (Nat.lt_log2_self (n:=x.maxValue)).le
  have hT := ordinary_scale_bound (by omega : 1≤n) hN
  have hpow : 1≤2^x.bits := Nat.one_le_two_pow
  have hnn : n^2≤n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr : 50*n^2≤2048*n^3 := Nat.le_trans (Nat.mul_le_mul_left _ hnn)
    (Nat.mul_le_mul_right _ (by decide))
  calc
    _ ≤ (25*n^2)*(2*2^x.bits) := Nat.mul_le_mul hT (by omega)
    _ = (50*n^2)*2^x.bits := by ring
    _ ≤ (2048*n^3)*2^x.bits := Nat.mul_le_mul_right _ hr
    _ ≤ 2^n*2^x.bits := Nat.mul_le_mul_right _ (poly_cube_room51 hn)
    _ = 2^(n+x.bits) := by rw [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

/-- The actual direct arena starts immediately after the two ordinary
    packed banks: F=allocEnd (A+4d) d d U U. It reserves eight C slots.
    This strengthens the older ordinary_arena_room bound just enough
    for the existing direct acceptance theorem, without moving banks. -/
theorem direct_arena_room_arithmetic51 {n b N : Nat} (hn : 2^256≤n)
    (hN : Stage49.Ties.Ceiling n N) (f : Nat → Nat)
    (hf : ∀ j, j<2*Stage49.RAM.middle n → f j≤2^b*(49*n^2)) :
    let d := Stage49.RAM.middle n
    let I := Stage49.Ties.dest n
    let A := gatherBase I n (Stage49.Ties.scale n N)
    let H := 1+rawTotal f (2*d)
    let U := «universe» H
    allocEnd (A+4*d) d d U U + 8*2^digits n < 2^wordLength n b := by
  dsimp only
  let d := Stage49.RAM.middle n
  let A := gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)
  let H := 1+rawTotal f (2*d)
  let U := «universe» H
  have hn' := Stage51.Probability.LossBudget.huge hn
  have hd : 2*d≤n := by unfold d Stage49.RAM.middle; omega
  have hD : digits n≤n := by unfold digits; omega
  have hT := ordinary_scale_bound (by omega : 1≤n) hN
  have hn3 : n≤n^3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (n:=n) (by omega) (by decide : 1≤3))
  have ht := Nat.mul_le_mul_left (38*n) hT
  rw [show 38*n*(25*n^2)=950*n^3 by ring] at ht
  have hA : A+4*d≤1082*n^3 := by
    unfold A gatherBase Stage49.Ties.dest
    omega
  have hA' : A+4*d≤2^n := hA.trans
    ((Nat.mul_le_mul_right _ (by decide : 1082≤2048)).trans (poly_cube_room51 hn))
  let X := 2^b*n^3
  have hX : 1≤X := Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by omega))
  have hR : rawTotal f (2*d)≤49*X := by
    calc
      _ ≤ (2*d)*(2^b*(49*n^2)) := rawTotal_le_bound f (2*d) _ hf
      _ ≤ n*(2^b*(49*n^2)) := Nat.mul_le_mul_right _ hd
      _ = 49*X := by unfold X; ring
  have h2H : 2*H≤2^(n+b) := by
    calc
      _ ≤ 100*X := by unfold H; omega
      _ = (100*n^3)*2^b := by unfold X; ring
      _ ≤ (2048*n^3)*2^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ 2^n*2^b := Nat.mul_le_mul_right _ (poly_cube_room51 hn)
      _ = _ := by rw [pow_add]
  have hU : U≤2^(2*(n+b)) := by
    unfold U «universe»
    calc
      _ ≤ 2^(n+b)*2^(n+b) := Nat.mul_le_mul h2H h2H
      _ = _ := by rw [←pow_add]; congr 1 <;> omega
  let V := 2^(2*(n+b))
  have hV : 2^n≤V := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : 2^digits n≤V := (Nat.pow_le_pow_right (by decide) hD).trans hV
  have hdV : 2^d≤V := (Nat.pow_le_pow_right (by decide) (by omega : d≤n)).trans hV
  have hfour : 4≤V := by
    change (2:Nat)^2 ≤ 2^(2*(n+b))
    exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)
  change allocEnd (A+4*d) d d U U+8*2^digits n < _
  calc
    _ ≤ 16*V := by unfold allocEnd; omega
    _ = 2^(4+2*(n+b)) := by unfold V; rw [pow_add]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

#print axioms direct_route_clock51
#print axioms direct_prefix_cap51
#print axioms direct_sum_pair_room51
#print axioms direct_target_room51
#print axioms direct_arena_room_arithmetic51
end Stage51.Composition
