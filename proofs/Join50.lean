import Start50

namespace Stage50.Path
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Lock Stage49.Bounds
open Stage49.RAM (middle Ready)
open Stage50.Opening Stage50.Endgame
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
variable {n N T : Nat} {x : Instance n}

def source (mid : List Instr) := full (Opening.first ++ mid)
theorem length (mid : List Instr) : (source mid).length = 57+mid.length+100 := by
  rw [source,size,List.length_append]; rfl

theorem margin (hg : guarded n x.bits) (ht : T ≤ 25*n^2) :
    16*(57*n+34+work n T) < ticks n := by
  have hn := hg.1
  have hw := Mask.cubic hg
  have he : n ≤ n^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have cost : 218*n*T + T*Find.charge n ≤ 6750*n^3 := by
    rw [Nat.mul_comm (218*n),←Nat.mul_add]
    have h : T*(218*n+Find.charge n) ≤ (25*n^2)*(270*n) :=
      Nat.mul_le_mul ht (by unfold Find.charge; omega)
    refine Nat.le_trans h (Nat.le_of_eq ?_)
    rw [show n^3 = n^2*n from Nat.pow_succ _ 2,show 6750 = 25*270 from rfl]
    ac_rfl
  unfold work
  omega

/-- Exact entry to the unresolved computation, with no condition on its
instructions or future random choices. -/
theorem enter (mid : List Instr) (ρ m : Memory x) (hg : guarded n x.bits)
    (hs : Seal x m (ticks n)) (hc : Copied x m) :
    ∃ t N z, t ≤ 57*n+34 ∧ Ready x ρ m 0 N z ∧ Seal x z (ticks n) ∧
      Traced (source mid) ρ ⟨0,0,m⟩ t ⟨57,n+2*middle n,z⟩ := by
  have e : ∃ tail, source mid = Opening.first ++ tail := by
    unfold source full Find.body
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,h⟩ := e
  rw [h]
  exact start tail ρ m hg hs hc

/-- Per-tape refinement. Append the concrete decoder to the same body for
which the estimate-producing trace is proved. No leaf is credited for
merely producing a decision bit. -/
theorem submit (mid : List Instr) (ρ m z u : Memory x) (r j k K : Nat)
    (d : Wire.Signal n (n*N+1)) (hg : guarded n x.bits)
    (e : Traced (source mid) ρ ⟨0,0,m⟩ j ⟨57,n+2*middle n,z⟩)
    (ej : j ≤ 57*n+34) (hz : Ready x ρ m 0 N z)
    (f : Traced (source mid) ρ ⟨57,n+2*middle n,z⟩ k ⟨57+mid.length,r,u⟩)
    (fk : 16*k ≤ 15*ticks n) (su : Seal x u (ticks n))
    (h₇ : u 7 = z 7)
    (h : Emit.Stream u n K (Endgame.first n (n*N+1)) (second n (n*N+1))
      (Emit.flat (Wire.matrix d))) (hit : Wire.hit x.a x.t d) :
    Found (source mid) x m ρ := by
  have ht : n*N+1 ≤ 25*n^2 := by
    have hN := hz.ceiling.2.1
    have hh := Nat.mul_le_mul_left n hN
    rw [Nat.mul_left_comm n 24] at hh
    have hp : 0 < n*n := Nat.mul_pos (by have := su.hn; omega) (by have := su.hn; omega)
    rw [Nat.pow_two]; omega
  have ha := margin hg ht
  apply Endgame.found (Opening.first ++ mid) ρ m u r (j+k) K d hg su ht
  · rw [List.length_append]
    exact e.join f
  · omega
  · exact ⟨by rw [h₇]; exact hz.factor,h⟩
  · exact hit

#print axioms length
#print axioms margin
#print axioms enter
#print axioms submit
end Stage50.Path
