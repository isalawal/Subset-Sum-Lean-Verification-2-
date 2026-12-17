import Signed50
import Run50

namespace Stage50.Lifted
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
set_option maxHeartbeats 1800000
variable {w H : Nat} {x y a b X Y : Key} {m : Mem w}

theorem exact_shift {u v c : BitVec w} (h : (2*H)*(2*H) ≤ 2^w)
    (hu : u.toNat = word H x) (hv : v.toNat = word H y) (hc : c.toNat = bias H)
    (hx : fits H x) (hy : fits H y) (hz : fits H (plus x y)) :
    (u+v-c).toNat = word H (plus x y) := by
  have e : u+v = BitVec.ofNat w (word H (plus x y)) + c := by
    have e := congrArg (BitVec.ofNat w) (sum hx hy hz)
    simpa [← hu,← hv,← hc,BitVec.ofNat_add] using e
  rw [e,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bound hz) h)]

/-- A and B are the two core records. Add the displacement from the
opposite side. Register 92 contains Y (left record), 93 contains X (right). -/
def fixup : List Instr :=
  [.add 95 90 93,.sub 95 95 94,.add 96 91 92,.sub 96 96 94]

structure Source (m : Mem w) (H : Nat) (a b Y X : Key) : Prop where
  room : (2*H)*(2*H) ≤ 2^w
  ca : (m 90).toNat = word H a
  cb : (m 91).toNat = word H b
  left : (m 92).toNat = word H Y
  right : (m 93).toNat = word H X
  offset : (m 94).toNat = bias H
  ha : fits H a
  hb : fits H b
  hx : fits H X
  hy : fits H Y
  hax : fits H (plus a X)
  hby : fits H (plus b Y)

theorem fixup_trace (pre tail : List Instr) (ρ : Mem w) (r : Nat)
    (h : Source m H a b Y X) :
    ∃ u, Traced (pre ++ (fixup ++ tail)) ρ ⟨pre.length,r,m⟩ 4 ⟨pre.length+4,r,u⟩ ∧
      (u 95).toNat = word H (plus a X) ∧ (u 96).toNat = word H (plus b Y) ∧
      ∀ i, i ≠ 95 → i ≠ 96 → u i = m i := by
  let P := pre ++ (fixup ++ tail)
  have g (i : Nat) (hi : i < 4) : P.getD (pre.length+i) .reject = fixup.getD i .reject := by
    simp only [P,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < fixup.length from hi)]
  have t := beginTrace P ρ pre.length r m
  have t1 := add (i:=95) (a:=90) (b:=93) t (g 0 (by decide)) rfl (by decide) (by decide)
  have t2 := sub (i:=95) (a:=95) (b:=94) t1 (g 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=96) (a:=91) (b:=92) t2 (g 2 (by decide)) rfl (by decide) (by decide)
  have t4 := sub (i:=96) (a:=96) (b:=94) t3 (g 3 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t4,exact_shift h.room h.ca h.right h.offset h.ha h.hx h.hax,
    exact_shift h.room h.cb h.left h.offset h.hb h.hy h.hby,?_⟩
  intro i hi hj
  simp [wr,hi,hj]
#print axioms exact_shift
#print axioms fixup_trace
end Stage50.Lifted
