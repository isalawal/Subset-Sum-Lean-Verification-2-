import DirectResources51

/-! The exact count correspondence for the two routed core banks. This
    is a resource proof for the existing direct acceptance candidate,
    not an additional conditional acceptance interface. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def reverseRaw51 (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k+1 => f k :: reverseRaw51 f k

private theorem reverse_raw_shift51 (f : Nat → Nat) (k : Nat) :
    reverseRaw51 f (k+1) = reverseRaw51 (fun i => f (i+1)) k ++ [f 0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (k+1)::reverseRaw51 f (k+1) =
      (f (k+1)::reverseRaw51 (fun i => f (i+1)) k)++[f 0]
    rw [ih]
    rfl

/-- Exact ordinary support of the actual low-to-high mask enumerator. -/
theorem raw_mask_support51 (f : Nat → Nat) (k v : Nat) :
    v∈Stage48.supp (reverseRaw51 f k) ↔ ∃ i, i<2^k ∧ maskSum f k i=v := by
  induction k generalizing v with
  | zero =>
    simp only [reverseRaw51,Stage48.supp,List.mem_singleton,pow_zero,maskSum]
    exact ⟨fun h => ⟨0,by decide,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  | succ k ih =>
    rw [reverseRaw51,Stage48.step,pow_succ]
    have hp : 0<2^k := Nat.pow_pos (by decide)
    constructor
    · rintro (h|⟨u,hu,he⟩)
      · obtain ⟨i,hi,eq⟩ := (ih v).mp h
        refine ⟨i,by omega,?_⟩
        simp [maskSum,Nat.mod_eq_of_lt hi,if_neg (show ¬2^k≤i by omega),eq]
      · obtain ⟨i,hi,eq⟩ := (ih u).mp hu
        refine ⟨i+2^k,by omega,?_⟩
        have hmod : (i+2^k)%2^k=i := by
          rw [Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt hi]
        rw [maskSum,hmod,if_pos (by omega),eq]
        omega
    · rintro ⟨i,hi,he⟩
      have hr : i%2^k<2^k := Nat.mod_lt _ hp
      have hm : maskSum f k (i%2^k)∈Stage48.supp (reverseRaw51 f k) :=
        (ih _).mpr ⟨_,hr,rfl⟩
      rw [maskSum] at he
      by_cases h : 2^k≤i
      · exact Or.inr ⟨_,hm,by rw [if_pos h] at he; omega⟩
      · exact Or.inl (by rw [if_neg h,Nat.add_zero] at he; rw [←he]; exact hm)

/-- The stored gathered array is the exact same list, just read backwards
    by the support recurrence. No choice of a representative is involved. -/
theorem reverse_raw_array51 {w A : Nat} {m : Mem w} (L : List (BitVec w))
    (ar : Stage51.Enum.Arr m A L) :
    reverseRaw51 (fun i => (m (A+i)).toNat) L.length = (L.map BitVec.toNat).reverse := by
  induction L generalizing A with
  | nil => rfl
  | cons x xs ih =>
    have h0 : m A=x := by simpa using ar 0 x (by simp)
    have htail : Stage51.Enum.Arr m (A+1) xs := by
      intro i z hi
      have h := ar (i+1) z (by simpa using hi)
      simpa only [Nat.add_assoc,Nat.add_comm i 1] using h
    rw [List.length_cons,reverse_raw_shift51]
    have hshift : (fun i => (m (A+(i+1))).toNat)=(fun i => (m (A+1+i)).toNat) := by
      funext i; rw [show A+(i+1)=A+1+i by omega]
    rw [hshift,ih _ htail]
    simp [h0,List.reverse_cons]

/-- Bias is an injective translation; actual distinct list cardinality
    equals the exact support width of the gathered raw array. -/
theorem biased_route_width51 (f : Nat → Nat) (d B : Nat) (l : List Nat)
    (nd : l.Nodup) (spec : ∀ v, v∈l ↔ ∃ i, i<2^d ∧ B+maskSum f d i=v) :
    Stage48.width (reverseRaw51 f d)=l.length := by
  let L := (Stage48.supp (reverseRaw51 f d)).map (B+·)
  have inc : Stage48.Increasing L := List.Pairwise.map _
    (fun _ _ h => Nat.add_lt_add_left h B) (Stage48.ordered _)
  have ndL : L.Nodup := inc.imp (fun h => Nat.ne_of_lt h)
  have same (v : Nat) : v∈L ↔ v∈l := by
    rw [spec]
    change v∈(Stage48.supp (reverseRaw51 f d)).map (B+·) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨i,hi,eq⟩ := (raw_mask_support51 f d u).mp hu
      exact ⟨i,hi,by rw [eq]; exact he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨maskSum f d i,(raw_mask_support51 f d _).mpr ⟨i,hi,rfl⟩,he⟩
  have le1 : L.length≤l.length := ndL.length_le_of_subset (fun {_} h => (same _).mp h)
  have le2 : l.length≤L.length := nd.length_le_of_subset (fun {_} h => (same _).mpr h)
  simpa only [L,List.length_map,Stage48.width] using Nat.le_antisymm le1 le2

-- A core prefix only uses its actual split flag. This is the exact
-- recursion of directWeights51 before the ordinary tails begin.
def reverseSelected51 (side : Nat) (a flag : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if flag k≠side then a k::reverseSelected51 side a flag k
      else reverseSelected51 side a flag k

private theorem direct_core_reverse51 (n d side : Nat) (a flag : Nat → Nat)
    (k : Nat) (hk : k≤2*d) :
    directWeights51 n d side a flag k=reverseSelected51 side a flag k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [directWeights51,reverseSelected51]
    unfold directPick51
    rw [if_pos (by omega),ih (by omega)]

private theorem selected_shift51 (side : Nat) (a flag : Nat → Nat) (k : Nat) :
    reverseSelected51 side a flag (k+1) =
      reverseSelected51 side (fun i => a (i+1)) (fun i => flag (i+1)) k ++
      (if flag 0≠side then [a 0] else []) := by
  induction k with
  | zero => simp [reverseSelected51]
  | succ k ih =>
    change (if flag (k+1)≠side then a (k+1)::reverseSelected51 side a flag (k+1)
      else reverseSelected51 side a flag (k+1)) =
        (if flag (k+1)≠side then a (k+1)::reverseSelected51 side (fun i => a (i+1)) (fun i => flag (i+1)) k
          else reverseSelected51 side (fun i => a (i+1)) (fun i => flag (i+1)) k) ++
          (if flag 0≠side then [a 0] else [])
    by_cases h : flag (k+1)≠side <;> simp [h,ih]

private theorem selected_congr51 (side : Nat) (a a' flag : Nat → Nat) (k : Nat)
    (h : ∀ i, i<k → a i=a' i) :
    reverseSelected51 side a flag k=reverseSelected51 side a' flag k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reverseSelected51,reverseSelected51,h k (by omega),ih (fun i hi => h i (by omega))]

/-- Exact order correspondence, using the physical flag stream from
    Ready.mask, including its side convention: side 0 selects true. -/
theorem selected_gather_reverse51 {w : Nat} (z : Mem w) (I J : Nat) (bs : List Bool)
    (b : Bool) (h : Stage49.Randomness.holds z J bs) :
    reverseSelected51 (!b).toNat (fun i => (z (I+i)).toNat)
      (fun i => (z (J+i)).toNat) bs.length =
      ((selectCore b (pairFlags z I bs)).map BitVec.toNat).reverse := by
  induction bs generalizing I J with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := h
    rw [List.length_cons,selected_shift51]
    have hi : (fun i => (z (I+(i+1))).toNat)=(fun i => (z (I+1+i)).toNat) := by
      funext i; rw [show I+(i+1)=I+1+i by omega]
    have hj : (fun i => (z (J+(i+1))).toNat)=(fun i => (z (J+1+i)).toNat) := by
      funext i; rw [show J+(i+1)=J+1+i by omega]
    rw [hi,hj,ih _ _ ht]
    cases b <;> cases c <;> simp [pairFlags,selectCore,hc,List.reverse_cons]

/-- The actual routed core list length is the selected direct core width.
    All data premises are already returned by opening_route_outputs;
    there is no support-size oracle. Apply once for each b. -/
theorem routed_core_width51 {w n d A I J B : Nat} {z out : Mem w}
    (a : Nat → Nat) (bs : List Bool) (b : Bool) (l : List Nat)
    (hlen : bs.length=2*d)
    (hflag : Stage49.Randomness.holds z J bs)
    (hread : ∀ i, i<2*d → a i=(z (I+i)).toNat)
    (hsel : (selectCore b (pairFlags z I bs)).length=d)
    (ar : Stage51.Enum.Arr out A (selectCore b (pairFlags z I bs)))
    (nd : l.Nodup)
    (spec : ∀ v, v∈l ↔ ∃ i, i<2^d ∧ B+maskSum (fun j => (out (A+j)).toNat) d i=v) :
    Stage48.width (directWeights51 n d (!b).toNat a
      (fun i => (z (J+i)).toNat) (2*d))=l.length := by
  have hh := selected_gather_reverse51 z I J bs b hflag
  rw [hlen] at hh
  have hr := reverse_raw_array51 (selectCore b (pairFlags z I bs)) ar
  rw [hsel] at hr
  rw [direct_core_reverse51 n d (!b).toNat a _ _ (by omega),
    selected_congr51 (!b).toNat a _ _ _ hread,hh,←hr]
  exact biased_route_width51 _ _ _ _ nd spec

#print axioms raw_mask_support51
#print axioms biased_route_width51
#print axioms selected_gather_reverse51
#print axioms routed_core_width51
end Stage51.Composition
