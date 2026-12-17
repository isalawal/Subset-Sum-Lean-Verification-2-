import Layout50
namespace Stage50.Endgame
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock Stage49.Bounds
open Wire
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n T B : Nat} {x : Instance n}

def full (pre : List Instr) := Find.body ((pre ++ setup) ++ Emit.code (pre.length+10))

theorem size (pre : List Instr) : (full pre).length = pre.length+100 := by
  simp only [full,Find.body,List.length_append,Find.length,Emit.length]
  rfl

theorem height (d : Signal n T) : (matrix d).length = T := List.length_ofFn

theorem width (d : Signal n T) : ∀ l ∈ matrix d, l.length = n := by
  intro l hl
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  exact List.length_ofFn

theorem emitted (hn : 1 ≤ n) (d : Signal n T) :
    Emit.rows n (matrix d) = List.ofFn fun j => List.ofFn (pair d j) := by
  simp only [Emit.rows,matrix,List.map_ofFn,Function.comp_def,Emit.row, Emit.value,
    Fix.exact_nibble hn]
  rfl

theorem good (hn : 1 ≤ n) (d : Signal n T) (h : hit x.a x.t d) :
    Find.Good x (Emit.rows n (matrix d)) := by
  obtain ⟨j,hj⟩ := h
  rw [emitted hn]
  exact ⟨List.ofFn (pair d j),List.mem_ofFn.mpr ⟨j,rfl⟩,(Mask.total x (pair d j)).trans hj⟩

def bank (m : Memory x) (K : Nat) (d : Signal n T) : Prop :=
  (m 7).toNat = T ∧ Emit.Stream m n K (first n T) (second n T) (Emit.flat (matrix d))

/-- Bound the whole tail with variables in the same order as the physical
loops. The caller can spend at least half the budget prior to the tail. -/
def work (n T : Nat) := 13 + 218*n*T + T*Find.charge n

theorem spare (hg : guarded n x.bits) (ht : T ≤ 25*n^2) : 2*work n T < ticks n := by
  have h := Mask.allowance hg ht
  have e : 218*n*T + T*Find.charge n ≤ T*(256*n+128) := by
    rw [Nat.mul_comm (218*n),← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold Find.charge
    omega
  unfold work
  omega

/-- The exact same list reads the signed numerators, decodes all rows and
submits the first valid witness. Tape cursor and prefix length are arbitrary. -/
theorem reached (pre : List Instr) (ρ m : Memory x) (r K : Nat) (d : Signal n T)
    (hg : guarded n x.bits) (hs : Seal x m B) (ht : T ≤ 25*n^2)
    (hv : bank (x:=x) m K d) (hit₀ : hit x.a x.t d) :
    ∃ j ≤ work n T, ∃ u, Traced (full pre) ρ ⟨pre.length,r,m⟩ j ⟨pre.length+89,r,u⟩ ∧
      (full pre).getD (pre.length+89) .reject = .accept ∧ Stage48.RAM.total x (u 2).toNat n = x.t := by
  have hn := hs.hn
  have pos : 0 < T := by obtain ⟨j,_⟩ := hit₀; exact Nat.zero_lt_of_lt j.isLt
  let p := pre ++ setup
  let q := p ++ Emit.code p.length
  let tail := Find.code q.length
  have pe : p.length = pre.length+10 := List.length_append
  have qe : q.length = p.length+45 := by rw [show q = p ++ Emit.code p.length from rfl,List.length_append,Emit.length]
  have E : full pre = Find.body q := by unfold full q; rw [pe]
  have safe := room hg ht
  obtain ⟨u,a,us,h₅₀,h₅₆,h₆₀,h₆₁,keep⟩ := start pre (Emit.code p.length ++ tail) ρ m r hs hv.1 safe
  have e₀ : pre ++ (setup ++ (Emit.code p.length ++ tail)) = full pre := by
    rw [E]; simp only [Find.body,q,p,tail,List.append_assoc]
  rw [e₀,←pe] at a
  have base := us.boundary
  have low : 128 ≤ addr n := by unfold addr; omega
  have sv := hv.2.keep (u:=u) (fun z hz => keep z (by unfold second first addr at hz; omega))
  have e₁ : p ++ (Emit.code p.length ++ tail) = full pre := by
    rw [E]; simp only [Find.body,q,tail,List.append_assoc]
  obtain ⟨t,tb,v,b,vs,startv,endv,written⟩ := Emit.run p tail ρ u r (addr n) (first n T) (second n T) K
    (matrix d) us (by rw [height]; exact pos) (width d) h₅₀ (by rw [height]; exact h₅₆)
    (by unfold addr; omega) h₆₀ h₆₁ (by rw [height]; exact Nat.le_refl _)
    (by rw [height]; unfold second first; omega)
    (by rw [height]; unfold second at safe; omega) (by rw [height]; exact safe) sv
  rw [e₁,←qe] at b
  obtain ⟨s,sb,z,c,accept⟩ := Find.run q ρ v r (addr n) (Emit.rows n (matrix d)) vs low
    startv (by rw [Emit.len]; exact endv) written (good (by omega) d hit₀)
  rw [←E] at c
  have loc : pre.length+89 = q.length+34 := by omega
  rw [loc]
  rw [Emit.len,height] at sb
  rw [height] at tb
  refine ⟨_,by unfold work; omega,z,(a.join b).join c,?_,accept⟩
  rw [E]
  exact Find.atCheck q 12 (by decide)

theorem found (pre : List Instr) (ρ m u : Memory x) (r k K : Nat) (d : Signal n T)
    (hg : guarded n x.bits) (hs : Seal x u B) (ht : T ≤ 25*n^2)
    (tr : Traced (full pre) ρ ⟨0,0,m⟩ k ⟨pre.length,r,u⟩)
    (hk : k + work n T < ticks n) (hv : bank (x:=x) u K d) (h : hit x.a x.t d) :
    Found (full pre) x m ρ := by
  obtain ⟨j,hj,v,t,a,b⟩ := reached pre ρ u r K d hg hs ht hv h
  exact ⟨k+j,by omega,_,tr.join t,a,b⟩

#print axioms size
#print axioms height
#print axioms width
#print axioms emitted
#print axioms good
#print axioms spare
#print axioms reached
#print axioms found
end Stage50.Endgame
