import Transfer
import Stage49.bounds.proof.Charged
import Coupling

/-! Gate C only. Independent conditional bridges; no new machine or analytic
assumptions are asserted. The actual draw-tree construction is still required. -/
namespace Stage51.Probability
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Bounds Stage49.Machine
open Stage49.Randomness Stage48.Randomness
open Stage48.Bounds (overhead sqrt_fits)
set_option maxHeartbeats 1800000

private theorem rotateFactors (a b c d : Nat) :
    a*b*c*d = c*(a*b*d) := by
  rw [Nat.mul_comm (a*b) c, Nat.mul_assoc]

private theorem joinFactors (a b c d : Nat) :
    (a*c)*(b*d) = a*b*c*d := by
  rw [Nat.mul_assoc a c (b*d), ← Nat.mul_assoc c b d,
    Nat.mul_comm c b, Nat.mul_assoc b c d, ← Nat.mul_assoc a b (c*d),
    ← Nat.mul_assoc (a*b) c d]

/-- The historical schedule_cap gives 2^n, which is not the required timer.
Reuse the stronger charged bound, once actual depth is proved <= schedule.
The sqrt-sized tables fit the existing n^(7/10) accounting envelope. -/
theorem horizon_from_schedule {n b q J Z g H : Nat}
    (hg : guarded n b) (hg' : (g-1)^2 < n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*g)) (hZ : Z ≤ 2^(17*g))
    (hH : H ≤ schedule n (targets n) q J Z (2^digits n)) :
    H ≤ ticks n := by
  have hgO : g ≤ overhead n := by
    have h := sqrt_fits (Nat.le_of_lt hg')
    omega
  have hj : J ≤ 2^(102*overhead n) :=
    Nat.le_trans hJ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 102 hgO))
  have hz : Z ≤ 2^(17*overhead n) :=
    Nat.le_trans hZ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 17 hgO))
  have hs : schedule n (targets n) q J Z (2^digits n) ≤ slots n q J Z := by
    unfold slots
    omega
  have hn : 0 < n := by have := hg.1; omega
  have hp : 0 < n^1000*(n+b+2)^39 :=
    Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos (by omega))
  exact Nat.le_trans hH (Nat.le_trans hs (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (schedule_charged hg hq hj hz)))

/-- The witness reference runs n+1 residuals. The old single-row schedule
must not silently be used as the whole tree's depth. Overcharge the entire
schedule (including the already shared prefix) n+1 times. Even sixteen
times the old charged slot envelope fits the unchanged timer. This is
only a resource inequality, not a claim of actual instruction refinement. -/
theorem all_probe_slots_charged {n b q J Z g : Nat}
    (hg : guarded n b) (hg' : (g-1)^2 < n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*g)) (hZ : Z ≤ 2^(17*g)) :
    16*(n+1)*(n^1000*(n+b+2)^39)*slots n q J Z ≤ ticks n := by
  have hgO : g ≤ overhead n := by
    have h := sqrt_fits (Nat.le_of_lt hg')
    omega
  have hj : J ≤ 2^(102*overhead n) :=
    Nat.le_trans hJ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 102 hgO))
  have hz : Z ≤ 2^(17*overhead n) :=
    Nat.le_trans hZ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 17 hgO))
  have hn : n+1 ≤ 2^overhead n := by
    have h := Stage48.Bounds.n_lt_exp (n := n) (by have := hg.1; omega)
    omega
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul (show 16 ≤ (2:Nat)^4 by decide) hn)
    (slots_fit hg.1 hq hj hz)
  rw [←Nat.pow_add,←Nat.pow_add] at h
  have hw : 2^(4+overhead n+(symmetric n+126*overhead n)) ≤
      2^(symmetric n+1000*overhead n+1000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = (n^1000*(n+b+2)^39)*(16*(n+1)*slots n q J Z) := rotateFactors 16 (n+1) (n^1000*(n+b+2)^39) (slots n q J Z)
    _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h hw)) (clock_capacity hg)

theorem all_probe_horizon {n b q J Z g H : Nat}
    (hg : guarded n b) (hg' : (g-1)^2 < n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*g)) (hZ : Z ≤ 2^(17*g))
    (hH : H ≤ (n+1)*schedule n (targets n) q J Z (2^digits n)) :
    H ≤ ticks n := by
  have hs : schedule n (targets n) q J Z (2^digits n) ≤ slots n q J Z := by
    unfold slots
    omega
  have hn : 0 < n := by have := hg.1; omega
  have hp : 0 < 16*(n^1000*(n+b+2)^39) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos (by omega)))
  calc
    H ≤ (n+1)*slots n q J Z := Nat.le_trans hH (Nat.mul_le_mul_left _ hs)
    _ ≤ (16*(n^1000*(n+b+2)^39))*((n+1)*slots n q J Z) :=
      Nat.le_mul_of_pos_left _ hp
    _ = 16*(n+1)*(n^1000*(n+b+2)^39)*slots n q J Z := joinFactors 16 (n+1) (n^1000*(n+b+2)^39) (slots n q J Z)
    _ ≤ ticks n := all_probe_slots_charged hg hg' hq hJ hZ

/-- All primary/secondary calls across every probe, not just a single row. -/
theorem all_probe_retry_allowance {n b q J Z g A : Nat}
    (hg : guarded n b) (hg' : (g-1)^2 < n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*g)) (hZ : Z ≤ 2^(17*g))
    (hA : A ≤ (n+1)*calls n (targets n) q) :
    1024*A ≤ 2^(n^2/3) := by
  have hcs : calls n (targets n) q ≤ schedule n (targets n) q J Z (2^digits n) := by
    have h := Nat.mul_le_mul_left (calls n (targets n) q) (show 1 ≤ n^3+1 by omega)
    rw [Nat.mul_one] at h
    unfold schedule
    omega
  have ha := all_probe_horizon hg hg' hq hJ hZ (Nat.le_trans hA (Nat.mul_le_mul_left _ hcs))
  have ht : ticks n ≤ 2^n := by
    unfold ticks
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1024 ≤ n := by have := hg.1; omega
  have hb := (schedule_bias (H := 0) (M := 0) hn (by simp) (by simp) (Nat.le_trans ha ht) b).2
  omega

/-- A uniform menu bound is sufficient for the modulo-remainder premise.
A product seed space need not itself fit: its component menus must fit. -/
theorem remainder_room {B d M : Nat} (hd : 0 < d) (hm : d ≤ M) :
    B%d ≤ M := Nat.le_trans (Nat.le_of_lt (Nat.mod_lt B hd)) hm

/-- Exact integer margin. Ideal risk <= 277/3072 and total exhaustion
<= 1/1024 give actual proposal-tree success >= 349/384.
This does not include official word bias (charged by Machine.correct). -/
theorem approx_margin {B M R A D H p : Nat} {T : Tree}
    (h : Approx B M R A D true T H p)
    (hR : 0 < R) (hcalls : 1024*A ≤ R)
    (hgood : 2795*D ≤ 3072*p) :
    ∃ e, Law B M D true T H e ∧ 349*D ≤ 384*e := by
  obtain ⟨e,he,hc⟩ := h
  refine ⟨e,he,?_⟩
  have h1 := Nat.mul_le_mul_left R hgood
  rw [Nat.mul_left_comm R 2795, Nat.mul_left_comm R 3072] at h1
  have h2 := Nat.mul_le_mul_left 3072 hc
  rw [Nat.mul_add] at h2
  have h3 := Nat.mul_le_mul_right D hcalls
  rw [Nat.mul_assoc] at h3
  have h4 : 349*(R*D) ≤ 384*(R*e) := by omega
  apply Nat.le_of_mul_le_mul_left _ hR
  rw [Nat.mul_left_comm R 349, Nat.mul_left_comm R 384]
  exact h4

/-- Exact frozen acceptance interface. No assertion that the actual tree,
mass, or true-leaf execution hypotheses have been constructed. -/
theorem success_from_approx {n H M D p R A : Nat} {x : Instance n}
    (P : List Instr) (m : Memory x) (T : Tree)
    (hH : H ≤ ticks n) (hM : M ≤ 2^(2*(n+x.bits)))
    (hD : 0 < D) (hR : 0 < R) (hcalls : 1024*A ≤ R)
    (hgood : 2795*D ≤ 3072*p)
    (law : Approx (2^wordLength n x.bits) M R A D true T H p)
    (found : ∀ ρ, T.read ρ = true → Found P x m ρ) :
    Success P x m := by
  obtain ⟨e,he,hm⟩ := approx_margin law hR hcalls hgood
  exact ⟨T,H,M,D,e,hH,hM,hD,by omega,he,found⟩

#print axioms horizon_from_schedule
#print axioms all_probe_slots_charged
#print axioms all_probe_horizon
#print axioms all_probe_retry_allowance
#print axioms remainder_room
#print axioms approx_margin
#print axioms success_from_approx
end Stage51.Probability
