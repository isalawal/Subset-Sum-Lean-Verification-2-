import GatherCores51

/-! Frozen milestone 1: connect the gathered core layout to the already
    verified scalar and packed-table routines. This block belongs on the
    search route AFTER the ordinary-support decision and primary draw.
    Registers 76 and 77 hold H and q supplied by that caller. No draw,
    ordinary-support computation, or bound generation is asserted here. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch)
open Stage50.Lifted (bias)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

def handoffCode : List Instr :=
  [.one 82,.sub 83 82 82,.sub 60 62 123,.add 68 63 83,.add 67 76 83,.add 62 77 83]

def HandoffAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 6 → P.getD (p+i) .reject = handoffCode.getD i .reject

theorem placed_handoff (pre tail : List Instr) :
    HandoffAt (pre ++ (handoffCode ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < handoffCode.length from hi)]

theorem handoff_trace {A d H q : Nat}
    (a : (m 62).toNat = A+d) (b : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (d2 : (m 84).toNat = d)
    (h : (m 76).toNat = H) (qv : (m 77).toNat = q)
    (e : HandoffAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,u⟩ ∧
      PrepRequest u A (A+2*d) d d H q ∧
      (∀ i, i ≠ 60 → i ≠ 62 → i ≠ 67 → i ≠ 68 → i ≠ 82 → i ≠ 83 → u i = m i) := by
  have hsrc : (m 62-m 123).toNat = A := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,a,d1]; omega),a,d1]
    omega
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := sub (i:=60) (a:=62) (b:=123) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=68) (a:=63) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=67) (a:=76) (b:=83) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=62) (a:=77) (b:=83) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t6,?_,?_⟩
  · constructor
    · simpa [wr] using hsrc
    · simpa [wr] using b
    · simpa [wr] using d1
    · simpa [wr] using d2
    · simpa [wr] using h
    · simpa [wr] using qv
  · intro i h60 h62 h67 h68 h82 h83
    simp [wr,h60,h62,h67,h68,h82,h83]

/-- Any protected source trace preserves the seal. Instantiate the Safe
    predicate at the existing clock value, so patching is the identity.
    This avoids re-proving the original-input frame at every interface. -/
theorem traced_keeps_seal {n B j : Nat} {x : Instance n}
    {P : List Instr} {ρ : Mem (wordLength n x.bits)}
    {s z : Config (wordLength n x.bits)}
    (tr : Traced P ρ s j z) (hs : Seal x s.mem B) : Seal x z.mem B := by
  induction j generalizing s with
  | zero =>
    have he : s = z := Outcome.running.inj tr.1
    simpa only [← he] using hs
  | succ j ih =>
    have hpatch : patch s.mem (s.mem 8).toNat = s.mem := by
      funext i
      by_cases hi : i = 8
      · subst i
        simp only [patch,ite_true]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (s.mem 8).isLt]
      · simp [patch,hi]
    have ok := (tr.2 0 (by omega) s rfl (s.mem 8).toNat).1
    rw [hpatch] at ok
    have he := tr.1
    rw [Steps,drive] at he
    cases ht : tick P ρ s with
    | halted b => rw [ht] at he; contradiction
    | running u =>
      rw [ht] at he
      have hu : Seal x u.mem B :=
        Stage49.Lock.next P ρ s.pc s.r s.mem B hs ok u (by cases s; exact ht)
      apply ih ?_ hu
      refine ⟨he,?_⟩
      intro i hi y hy
      exact tr.2 (i+1) (by omega) y (by simpa only [Steps,drive,ht] using hy)

/-- Once the gathered layout and scalar words are present, run the actual
    adapter, scalar preparation and packing in one trace, charging all
    instructions. The raw arrays and protected input survive. The caller
    must establish the selected modulus and the coordinate bound. -/
theorem handoff_pack_trace {n B A d H q : Nat} {x : Instance n}
    {P : List Instr} {m ρ : Mem (wordLength n x.bits)} {p : Nat}
    (hs : Seal x m B)
    (a : (m 62).toNat = A+d) (b : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (d2 : (m 84).toNat = d)
    (h : (m 76).toNat = H) (qv : (m 77).toNat = q)
    (hA : 128 ≤ A) (hd : 0 < d) (hH : 0 < H)
    (fence : (m 127).toNat ≤ A)
    (room : A+4*d < 2^wordLength n x.bits)
    (ur : «universe» H < 2^wordLength n x.bits)
    (e : HandoffAt P p) (sc : PrepScalarAt P (p+6))
    (pa : PackAt P (p+21)) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (21+16*d) ⟨p+29,r,u⟩ ∧
      AllocInput u (A+4*d) (A+2*d) (A+3*d) d d («universe» H) («universe» H) ∧
      (u 86).toNat = bias H ∧ u 87 = u 86 ∧ u 94 = u 86 ∧
      (u 63).toNat = 2*H ∧ (u 62).toNat = q ∧
      (∀ j, j < 2*d → u (A+2*d+j) = packedWord (u 63) (u 62) (m (A+j))) ∧
      (u 7 = m 7) ∧ Seal x u B ∧
      (∀ i, 128 ≤ i → (i < A+2*d ∨ A+4*d ≤ i) → u i = m i) := by
  obtain ⟨v,ta,req,fa⟩ := handoff_trace a b d1 d2 h qv e ρ r
  have fr (i : Nat) (hi : 128 ≤ i) : v i = m i :=
    fa i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have fv : (v 127).toNat ≤ A+2*d := by
    rw [fa 127 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    omega
  have disj : A+(d+d) ≤ A+2*d := by omega
  have cap : A+2*d+(d+d) < 2^wordLength n x.bits := by omega
  have pos : 0 < d+d := by omega
  have pl : PrepScalarAt P (p+6) := sc
  have pk : PackAt P (p+6+15) := by simpa only [show p+6+15=p+21 by omega] using pa
  obtain ⟨u,tb,ai,b86,b87,b94,r63,r62,words,fu,frame⟩ :=
    prepare_packed_trace req hH pos hA disj fv cap ur pl pk ρ r
  have whole : Traced P ρ ⟨p,r,m⟩ (21+16*d) ⟨p+29,r,u⟩ := by
    have tr := ta.join tb
    simpa only [show 6+(15+8*(d+d))=21+16*d by omega,
      show p+6+23=p+29 by omega] using tr
  have ai' : AllocInput u (A+4*d) (A+2*d) (A+3*d) d d («universe» H) («universe» H) := by
    have he : A+2*d+d = A+3*d := by omega
    rw [he] at ai
    have hf : A+3*d+d = A+4*d := by omega
    rw [hf] at ai
    exact ai
  -- Reuse the deterministic component traces to recover the factor frame,
  -- which the earlier existential composition did not expose.
  obtain ⟨y,ty,ay,by86,by87,by94,ry63,ry62,iv,fy⟩ :=
    prep_scalar_trace req hH hA disj fv cap ur pl ρ r
  obtain ⟨u',tz,iz,fz⟩ := pack_all iv pos pk ρ r
  have tz' : Traced P ρ ⟨p+6,r,v⟩ (15+8*(d+d)) ⟨p+6+23,r,u'⟩ := by
    simpa only [Nat.sub_zero,show p+6+15+8=p+6+23 by omega] using ty.join tz
  have eq : u' = u := congrArg Config.mem (Outcome.running.inj (tz'.1.symm.trans tb.1))
  have factor : u 7 = m 7 := by
    rw [← eq,fz 7 (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)),
      fy 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fa 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨u,whole,ai',b86,b87,b94,r63,r62,?_,factor,traced_keeps_seal whole hs,?_⟩
  · intro j hj
    rw [← fr (A+j) (by omega)]
    exact words j (by omega)
  · intro i hi outside
    exact (frame i hi (by omega)).trans (fr i hi)

#print axioms placed_handoff
#print axioms handoff_trace
#print axioms traced_keeps_seal
#print axioms handoff_pack_trace
end Stage51.Composition
