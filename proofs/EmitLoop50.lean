import EmitStore50
import Scalar50
namespace Stage50.Emit
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock Stage50.Fix
variable {w a k n K i j : Nat} {P : List Instr} {m u : Mem w}
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

abbrev Pair := Int × Int
abbrev Raw := List (Pair × Pair)

def Stream (m : Mem w) (n K i j : Nat) (cs : List Pair) : Prop :=
  ∀ h p, cs[h]? = some p →
    Signed m (i+9*h) (digits n) K p.1 ∧ Signed m (j+9*h) (digits n) K p.2

def value (n : Nat) (p : Pair) : Nat := nibble p.1 p.2 (digits n).prod

def Written (m : Mem w) (n a : Nat) (cs : List Pair) : Prop :=
  ∀ h p, cs[h]? = some p → (m (a+h)).toNat = value n p

def Frame (m u : Mem w) (a b : Nat) : Prop :=
  ∀ z, z < 60 ∨ 73 < z → z < a ∨ b ≤ z → u z = m z

def body (k : Nat) := scalar k ++ report k
def code (k : Nat) := initCode ++ body (k+3)

theorem length (k : Nat) : (code k).length = 45 := rfl

theorem Stream.keep {cs : List Pair} (h : Stream m n K i j cs)
    (f : ∀ z, i ≤ z ∨ j ≤ z → u z = m z) : Stream u n K i j cs := by
  intro l p hp
  obtain ⟨hx,hy⟩ := h l p hp
  exact ⟨hx.stay (fun z hz _ => f z (by omega)),hy.stay (fun z hz _ => f z (by omega))⟩

theorem Stream.rest {cs : List Pair} {p : Pair} (h : Stream m n K i j (p::cs)) :
    Stream m n K (i+9) (j+9) cs := by
  intro l q hq
  rw [show i+9+9*l=i+9*(l+1) by omega,show j+9+9*l=j+9*(l+1) by omega]
  exact h (l+1) q (by simpa using hq)

theorem loop (ρ : Mem w) (r : Nat) (pos : Placed P k (body k)) (cs : List Pair)
    (hw : 5 ≤ w) (hn : 1 ≤ n) (ha : 128 ≤ a) (hb : (m 127).toNat ≤ a)
    (hc : (m 73).toNat = a) (hd : (m 56).toNat = a+cs.length) (ho : (m 71).toNat = 1)
    (hx : (m 60).toNat = i) (hy : (m 61).toNat = j)
    (hi : a+cs.length ≤ i) (hj : a+cs.length ≤ j)
    (wi : i+9*cs.length < 2^w) (wj : j+9*cs.length < 2^w)
    (v : Stream m n K i j cs) :
    ∃ t ≤ 109*cs.length, ∃ z, Traced P ρ ⟨loopPC k cs.length,r,m⟩ t ⟨k+42,r,z⟩ ∧
      Written z n a cs ∧ Frame m z a (a+cs.length) ∧
      (z 60).toNat = i+9*cs.length ∧ (z 61).toNat = j+9*cs.length := by
  induction cs generalizing m a i j with
  | nil =>
    refine ⟨0,by simp,_,beginTrace P ρ (k+42) r m,?_,fun _ _ _ => rfl,hx,hy⟩
    intro h p hp; simp at hp
  | cons p cs ih =>
    rw [List.length_cons] at hd hi hj wi wj ⊢
    obtain ⟨vx,vy⟩ := v 0 p rfl
    obtain ⟨t,ht,u,hu,hu₁,hu₂,hu₃,fu⟩ := scalar_run ρ r (Placed.fst (Q:=scalar k) pos)
      hw hn hx hy (by omega) (by omega) (by omega) (by omega) vx vy
    obtain ⟨y,hz,hz₁,hz₂,fz⟩ := report_trace (m:=u) ρ r cs.length
      (Placed.snd (Q:=scalar k) pos) (a:=a)
      (by rw [fu 127 (by decide)]; exact hb) ha (by rw [fu 73 (by decide),hc])
      (by rw [fu 71 (by decide), ho]) (by rw [fu 56 (by decide)]; omega)
    have f (l : Nat) (hl : l < 60 ∨ 73 < l) (ne : l ≠ a) : y l = m l := by
      rw [fz l ne (by omega),fu l (by omega)]
    have v' : Stream y n K (i+9) (j+9) cs :=
      v.rest.keep (fun z h => f z (by omega) (by omega))
    obtain ⟨s,hs,z,run,out,fr,xi,yj⟩ := ih (a:=a+1) (by omega)
      (by rw [f 127 (by decide) (by omega)]; omega) hz₂
      (by rw [f 56 (by decide) (by omega)]; omega)
      (by rw [fz 71 (by omega) (by decide),fu 71 (by decide)]; exact ho)
      (by rw [fz 60 (by omega) (by decide)]; exact hu₁)
      (by rw [fz 61 (by omega) (by decide)]; exact hu₂)
      (by omega) (by omega) (by omega) (by omega) v'
    refine ⟨t+3+s,by omega,z,?_,?_,?_,by omega,by omega⟩
    · exact (hu.join hz).join run
    · intro h q hq
      cases h with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hq
        subst q
        rw [Nat.add_zero,fr a (by omega) (by omega),hz₁,hu₃]
        rfl
      | succ h =>
        rw [show a+h.succ=a+1+h by omega]
        exact out h q (by simpa using hq)
    · intro l hl h'
      rw [fr l hl (by omega),f l hl (by omega)]

theorem trace (ρ : Mem w) (r : Nat) (pos : Placed P k (code k)) (cs : List Pair)
    (hw : 5 ≤ w) (hn : 1 ≤ n) (hp : 0 < cs.length) (ha : 128 ≤ a)
    (hb : (m 127).toNat ≤ a) (hc : (m 50).toNat = a) (hd : (m 56).toNat = a+cs.length)
    (hx : (m 60).toNat = i) (hy : (m 61).toNat = j)
    (hi : a+cs.length ≤ i) (hj : a+cs.length ≤ j)
    (wi : i+9*cs.length < 2^w) (wj : j+9*cs.length < 2^w)
    (v : Stream m n K i j cs) :
    ∃ t ≤ 3+109*cs.length, ∃ z, Traced P ρ ⟨k,r,m⟩ t ⟨k+45,r,z⟩ ∧
      Written z n a cs ∧ Frame m z a (a+cs.length) ∧
      (z 60).toNat = i+9*cs.length ∧ (z 61).toNat = j+9*cs.length := by
  obtain ⟨u,t,ho,hu,f⟩ := init_trace (m:=m) ρ r (Placed.fst (Q:=initCode) pos) hw
  obtain ⟨s,hs,z,run,wr,fr,xi,yj⟩ := loop (m:=u) (a:=a) (i:=i) (j:=j)
    ρ r (Placed.snd (Q:=initCode) pos) cs hw hn ha
    (by rw [f _ (by decide)]; exact hb) (by rw [hu,hc]) (by rw [f _ (by decide),hd])
    ho (by rw [f _ (by decide),hx]) (by rw [f _ (by decide),hy]) hi hj wi wj
    (v.keep (fun l hl => f l (by omega)))
  rw [loopPC,ite_eq_right (by omega)] at run
  refine ⟨3+s,by omega,z,t.join run,wr,?_,xi,yj⟩
  intro l hl h'
  rw [fr l hl h',f l (by omega)]

#print axioms length
#print axioms Stream.keep
#print axioms Stream.rest
#print axioms loop
#print axioms trace
end Stage50.Emit
