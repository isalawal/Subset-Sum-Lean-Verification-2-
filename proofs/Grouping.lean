import Fourier

/-! Sum a class once even when multiple reconstructions reach it.
The split identity works at any arity by repeated application. -/
namespace Stage48.Reduction
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {P n : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Key := ℕ × ℕ

/-- The second component is an *unreduced* sum of residues. -/
def key (P : ℕ) (c : Fin n → ℕ) (S : Mask n) : Key :=
  (weight c S, weight (fun i => c i % P) S)

theorem key_union (P : ℕ) (c : Fin n → ℕ) {S T : Mask n} (h : Disjoint S T) :
    key P c (S ∪ T) = key P c S + key P c T := by
  simp [key,weight,sum_union h,Prod.mk_add_mk]

theorem separate {A B : Mask n} (h : Disjoint A B) (f : Mask n → ℂ) :
    (∑ S ∈ (A ∪ B).powerset, f S) =
      ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, f (X ∪ Y) := by
  rw [← sum_product _ _ (fun p => f (p.1 ∪ p.2))]
  refine sum_bij' (fun S _ => (S ∩ A, S ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hx) (mem_powerset.mp hy))
  · intro S hs
    exact (inter_union_distrib_left S A B).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have h1 := mem_powerset.mp hx
    have h2 := mem_powerset.mp hy
    have ha : p.1 ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1 h)
    have hb : p.2 ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2 h.symm)
    simp [union_inter_distrib_right,inter_eq_left.mpr h1,inter_eq_left.mpr h2,ha,hb]
  · intro S hs
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hs)]

variable [NeZero P]

def support (P : ℕ) (c : Fin n → ℕ) (A : Mask n) := A.powerset.image (key P c)

def packet (c : Fin n → ℕ) (x : Phase P n) (A : Mask n) (j : Key) :=
  ∑ S ∈ A.powerset.filter (fun S => key P c S = j), phase x S

theorem compress (c : Fin n → ℕ) (x : Phase P n) (A : Mask n) (F : Key → ℂ) :
    (∑ j ∈ support P c A, packet c x A j * F j) =
      ∑ S ∈ A.powerset, phase x S * F (key P c S) := by
  have hm : ∀ S ∈ A.powerset, key P c S ∈ support P c A :=
    fun S h => mem_image.mpr ⟨S,h,rfl⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  rw [packet,sum_mul]
  apply sum_congr rfl
  intro S hs
  rw [(mem_filter.mp hs).2]

theorem phase_union (x : Phase P n) {A B : Mask n} (h : Disjoint A B) :
    phase x (A ∪ B) = phase x A * phase x B := by
  rw [phase,phase,phase,sum_union h,char_add]

/-- A class is an alias iff the integer sum differs but the residue agrees. -/
def tag (P t : ℕ) (j : Key) : ℂ :=
  if j.2 % P = t % P ∧ j.1 ≠ t then 1 else 0

open scoped Fin.NatCast

theorem key_mod (c : Fin n → ℕ) (S : Mask n) :
    ((key P c S).2:Fin P) = (weight c S : Fin P) := by
  apply Fin.ext
  simp only [key,weight,Fin.val_natCast]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    calc
      (c i % P + ∑ x ∈ S, c x % P) % P =
          ((c i % P) % P + (∑ x ∈ S, c x % P) % P) % P :=
        Nat.add_mod _ _ _
      _ = (c i % P + (∑ x ∈ S, c x) % P) % P := by
        simp only [Nat.mod_mod, ih]
      _ = (c i + ∑ x ∈ S, c x) % P := (Nat.add_mod _ _ _).symm

theorem carry (c : Fin n → ℕ) (S : Mask n) (t : ℕ) (hn : 0 < n)
    (h : (weight c S : Fin P) = (t:Fin P)) :
    ∃ j < n, (key P c S).2 = t % P + j*P := by
  have hp := NeZero.pos P
  have hm := congrArg Fin.val ((key_mod c S).trans h)
  simp only [Fin.val_natCast] at hm
  have hsum := sum_le_card_nsmul S (fun i => c i%P) (P-1)
    (fun i _ => Nat.le_pred_of_lt (Nat.mod_lt _ hp))
  rw [smul_eq_mul] at hsum
  have hc := (card_le_univ S).trans_eq (Fintype.card_fin _)
  refine ⟨(key P c S).2/P,(Nat.div_lt_iff_lt_mul hp).mpr ?_,?_⟩
  · exact (hsum.trans (Nat.mul_le_mul_right _ hc)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega) hn)
  · rw [← hm,Nat.mul_comm _ P,Nat.mod_add_div]

theorem alias_tags (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) :
    aliases c x t = ∑ S ∈ (univ : Mask n).powerset, phase x S * tag P t (key P c S) := by
  apply sum_congr rfl
  intro S _
  have he : (key P c S).2 % P = t % P ↔ (weight c S:Fin P) = (t:Fin P) := by
    rw [← key_mod c S]
    exact (by simp [Fin.ext_iff,Fin.val_natCast])
  simp only [tag,he,show (key P c S).1 = weight c S by rfl]
  split <;> simp

/-- Replace one block by its grouped support in an arbitrary surrounding
computation. Repeating this step also covers the two-core, two-tail split. -/
theorem split_packet (c : Fin n → ℕ) (x : Phase P n) {A B : Mask n} (h : Disjoint A B)
    (F : Key → ℂ) :
    (∑ S ∈ (A ∪ B).powerset, phase x S * F (key P c S)) =
      ∑ j ∈ support P c A, packet c x A j *
        ∑ T ∈ B.powerset, phase x T * F (j + key P c T) := by
  rw [separate h,compress]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  have hd := Disjoint.mono (mem_powerset.mp hs) (mem_powerset.mp ht) h
  rw [phase_union x hd,key_union P c hd,mul_assoc]

theorem split_two (c : Fin n → ℕ) (x : Phase P n) {A B : Mask n} (h : Disjoint A B)
    (F : Key → ℂ) :
    (∑ S ∈ (A ∪ B).powerset, phase x S * F (key P c S)) =
      ∑ j ∈ support P c A, packet c x A j *
        ∑ k ∈ support P c B, packet c x B k * F (j + k) := by
  rw [split_packet c x h]
  exact sum_congr rfl fun j _ => congrArg (packet c x A j * ·)
    (compress c x B (fun k => F (j + k))).symm

/-- v44 alias class name consists of two paired keys and a middle mask. -/
theorem three_blocks (c : Fin n → ℕ) (x : Phase P n) (t : ℕ)
    {L R M : Mask n} (h : L ∪ (R ∪ M) = univ)
    (hL : Disjoint L (R ∪ M)) (hR : Disjoint R M) :
    aliases c x t =
      ∑ j ∈ support P c L, packet c x L j *
        ∑ k ∈ support P c R, packet c x R k *
          ∑ Z ∈ M.powerset, phase x Z * tag P t (j + (k + key P c Z)) := by
  rw [alias_tags,← h,split_packet c x hL]
  apply sum_congr rfl
  intro j _
  rw [split_packet c x hR (fun k => tag P t (j + k))]

/-- Four paired keys suffice in the symmetric scheme. Reconstructed keys
must actually belong to the supports. Repeated hits do not increase the sum. -/
theorem four_blocks (c : Fin n → ℕ) (x : Phase P n) (t : ℕ)
    {A B L R : Mask n} (h : A ∪ (B ∪ (L ∪ R)) = univ)
    (hA : Disjoint A (B ∪ (L ∪ R))) (hB : Disjoint B (L ∪ R)) (hL : Disjoint L R) :
    aliases c x t =
      ∑ a ∈ support P c A, packet c x A a *
        ∑ b ∈ support P c B, packet c x B b *
          ∑ l ∈ support P c L, packet c x L l *
            ∑ r ∈ support P c R, packet c x R r * tag P t (a + (b + (l + r))) := by
  rw [alias_tags,← h,split_packet c x hA]
  apply sum_congr rfl
  intro a _
  rw [split_packet c x hB (fun j => tag P t (a + j))]
  apply congrArg (packet c x A a * ·)
  apply sum_congr rfl
  intro b _
  rw [split_two c x hL (fun j => tag P t (a + (b + j)))]

#print axioms separate
#print axioms compress
#print axioms carry
#print axioms split_packet
#print axioms three_blocks
#print axioms four_blocks
end
end Stage48.Reduction
