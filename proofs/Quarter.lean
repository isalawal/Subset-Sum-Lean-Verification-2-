import SmallLayerTheorem

/-! The deletion budget at retention parameters 1/4 and 1/7. The families,
the deletion cost, and their ordinary finite-set interface come from v44. -/
open SmallLayer.Cube Finset
open scoped Classical
namespace Stage48.Frontier

theorem section_bound (a b x y C : ℕ) (hba : b ≤ a)
    (hx : a*x ≤ C) (hy : b*y ≤ C) (h : y ≤ 2*x) :
    (3*a+b)*(6*x+y) ≤ 28*C := by
  by_cases hb : 2*b ≤ a
  · calc
      _ ≤ (3*a+b)*(8*x) := Nat.mul_le_mul_left _ (by omega)
      _ = (6*a+2*b)*(4*x) := by ring
      _ ≤ (7*a)*(4*x) := Nat.mul_le_mul_right _ (by omega)
      _ = 28*(a*x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  · have hab : 0 < a*b := Nat.mul_pos (by omega) (by omega)
    apply le_of_mul_le_mul_left _ hab
    have hq : (3*a+b)*(6*b+a) ≤ 28*(a*b) := by
      have : a ≤ 2*b := by omega
      nlinarith [Nat.mul_le_mul hba this]
    calc
      _ = (3*a+b)*(6*b*(a*x)+a*(b*y)) := by ring
      _ ≤ (3*a+b)*(6*b*C + a*C) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
      _ = (3*a+b)*(6*b+a)*C := by ring
      _ ≤ 28*(a*b)*C := Nat.mul_le_mul_right _ hq
      _ = _ := by ring

def total (r : ℕ) : (n : ℕ) → (Mask n → ℕ) → ℕ
  | 0, g => g .nil
  | n+1, g => r * total r n (fun u => g (.off u)) + total r n (fun u => g (.on u))

theorem total_mono (r : ℕ) : ∀ (n : ℕ) (g h : Mask n → ℕ),
    (∀ u, g u ≤ h u) → total r n g ≤ total r n h := by
  intro n
  induction n with
  | zero => exact fun _ _ h => h .nil
  | succ n ih =>
    intro g h hh
    exact Nat.add_le_add (Nat.mul_le_mul_left r (ih _ _ fun u => hh (.off u)))
      (ih _ _ fun u => hh (.on u))

theorem total_mul (r b : ℕ) : ∀ (n : ℕ) (g : Mask n → ℕ),
    total r n (fun u => b * g u) = b * total r n g := by
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih => intro g; simp only [total,ih]; ring

noncomputable def weight {n : ℕ} (f : Family n) :=
  total 3 n (fun u => if member f u then 1 else 0)

theorem weight_mono {n : ℕ} (l r : Family n) (h : included l r) :
    weight l ≤ weight r := by
  apply total_mono
  intro u
  have hs := (included_iff_member l r).mp h u
  split <;> split <;> first | omega | tauto

theorem weight_zero {n : ℕ} (f : Family n) (h : SmallLayer.Cube.card f = 0) :
    weight f = 0 := by
  have hz : (fun u => if member f u then 1 else 0 : Mask n → ℕ) =
      (fun u => 0 * cost f u) := by
    funext u
    have hn : ¬member f u := fun hm => (Nat.ne_of_gt (member_pos f u hm)) h
    simp [hn]
  rw [weight,hz,total_mul,zero_mul]

theorem quarter_tree : ∀ {n : ℕ} (f : Family n),
    hereditary f → weight f * total 6 n (cost f) ≤ 28^n := by
  intro n f
  induction f with
  | leaf b => intro _; cases b <;> simp [weight,member,total,cost]
  | @fork n l r ihl ihr =>
    intro hh
    let y := total 6 n (fun u => cost (.fork l r) (.on u))
    have hy : y ≤ 2*total 6 n (cost l) := by
      rw [←total_mul]
      apply total_mono
      intro u
      simp only [cost]
      split
      · exact le_rfl
      · exact min_le_left _ _
    have hb : weight r * y ≤ 28^n := by
      by_cases hr : SmallLayer.Cube.card r = 0
      · simp [weight_zero r hr]
      have hu : y ≤ total 6 n (cost r) := by
        apply total_mono
        intro u
        simp only [cost,if_neg hr]
        exact min_le_right _ _
      exact (Nat.mul_le_mul_left _ hu).trans (ihr hh.2.1)
    rw [pow_succ',show weight (.fork l r) = 3*weight l+weight r from rfl]
    exact section_bound _ _ _ _ _ (weight_mono r l hh.2.2) (ihl hh.1) hb hy

theorem total_sets (r : ℕ) : ∀ (n : ℕ) (f : Finset ℕ → ℕ),
    total r n (fun u => f (toSet u)) =
      ∑ s ∈ cubeSets n, r^(n-s.card) * f s := by
  intro n
  induction n with
  | zero => intro f; simp [total,SmallLayer.Cube.toSet,cubeSets]
  | succ n ih =>
    intro f
    change r * total r n (fun u => f (toSet u)) +
      total r n (fun u => f (insert n (toSet u))) = _
    rw [ih f,ih (fun s => f (insert n s)),sum_cubeSets_succ,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro s hs
      have hc := cubeSets_card_le hs
      rw [show n+1-s.card = (n-s.card)+1 by omega,pow_succ']
      ring
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.card_insert_of_not_mem (cubeSets_not_mem hs)]
      simp

def mass (n : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  ∑ U ∈ F, 3^(n-U.card)

theorem quarter_budget (n : ℕ) (F : Finset (Finset ℕ))
    (hc : F ⊆ cubeSets n) (hp : 0 < F.card)
    (hd : ∀ j u : Finset ℕ, j ⊆ u → u ∈ F → j ∈ F) :
    mass n F * (∑ U ∈ cubeSets n, 6^(n-U.card)*deletionWeight F U) ≤ 28^n := by
  let f := fromPred n (fun u => u ∈ F)
  have hw : weight f = mass n F := by
    unfold weight f
    simp only [member_fromPred]
    rw [total_sets 3 n (fun s => if s ∈ F then 1 else 0)]
    simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter]
    have he : (cubeSets n).filter (fun s => s ∈ F) = F := by
      ext s
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hc h,h⟩⟩
    rw [he,mass]
  have he : cost f = fun u => deletionWeight F (toSet u) :=
    funext (cost_eq_deletionWeight n F hc hp hd)
  have h := quarter_tree f (hereditary_fromPred n _ hd)
  rwa [hw,he,total_sets 6 n (deletionWeight F)] at h

#print axioms Stage48.Frontier.section_bound
#print axioms Stage48.Frontier.quarter_tree
#print axioms Stage48.Frontier.quarter_budget
end Stage48.Frontier
