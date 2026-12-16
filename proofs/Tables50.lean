import Honesty50
import HitMass

/-! The table side of Limits. Only the first moments for each pattern
and absence of all its designated rows at a fixed block are needed. -/
namespace Stage50.Shared.Grid
open Stage47 Stage48.Reduction Stage48.Retune Stage49.Sampling SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {P n g U J l : ℕ} [NeZero P] [NeZero U] {c : Fin n → ℕ} {s : Fin J → Pattern}

def pairLaw (P n U : ℕ) [NeZero P] [NeZero U] : Law (Fin U × Phase P n) :=
  (Stage50.Shared.avg (Fin U)).bind (fun u =>
    (Stage50.Shared.avg (Phase P n)).bind (fun x => Law.certain (u,x)))

theorem integral (f : Fin U → Phase P n → ℝ) :
    (pairLaw P n U).ev (fun z => f z.1 z.2) = circleMean (fun u => circleMean (f u)) := by
  simp only [pairLaw,Law.bind,Law.certain,mean]

theorem budget {α ι : Type} [Fintype ι] (p : Law α) (f : ι → α → ℝ) (d : ℝ)
    (h : ∀ i, p.ev (f i) ≤ d) :
    p.ev (fun z => ∑ i, f i z) ≤ Fintype.card ι * d := by
  rw [p.finite_sum]
  apply (sum_le_sum (fun i _ => h i)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]

def miss (l : ℕ) := Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2)
def ratio (n g : ℕ) := unitWeight (-6*(n:ℝ)/100000000+g+3)

/-- Useful at a designated block after the independent row draw has
been identified with its table-seed marginal. -/
theorem rows {a D p : ℝ} {N d : ℕ} (h : p ≤ 1)
    (hm : 1/(2*unitWeight ((a*D+eps)*d)) ≤ p)
    (hr : unitWeight ((a*D+4*eps)*d) ≤ N) (hd : l ≤ d) :
    (1-p)^N ≤ miss l := by
  apply (Stage49.Checksum.failure h hm hr).trans
  apply Real.exp_le_exp.mpr
  have e : unitWeight (3*(l:ℝ)/100000000) ≤ unitWeight (3*eps*d) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ lambda_pos.le
    unfold eps
    linarith only [show (l:ℝ) ≤ d by exact_mod_cast hd]
  linarith only [e]

theorem aggregate (r : Grid P g U c s) (hn : 0 < n)
    (hm : ∀ j, (pairLaw P n U).ev (fun z => r.load j z.1 z.2) ≤ 3*ratio n g)
    (hr : ∀ (x : Phase P n) k b,
      circleMean (fun u => Law.indicator (r.uncovered k b u x)) ≤ miss l) :
    dishonest c s r.plans ≤
      (P:ℝ)*g*Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2) +
      3*J*unitWeight (-6*(n:ℝ)/100000000+g+3) := by
  let p := pairLaw P n U
  let f := fun k b (z : Fin U × Phase P n) => Law.indicator (r.uncovered k b z.1 z.2)
  have e (k b) : p.ev (f k b) ≤ miss l := by
    rw [show f k b = fun z => Law.indicator (r.uncovered k b z.1 z.2) by rfl,
      integral (fun u x => Law.indicator (r.uncovered k b u x)),swap,←mean]
    apply le_trans _ ((Stage50.Shared.avg (Phase P n)).const _).le
    exact (Stage50.Shared.avg _).mono (fun x => hr x k b)
  have lower := p.mono (fun z => r.point hn z.1 z.2)
  rw [integral (fun u x => Law.indicator (¬Honest c x s (trials (r.plans u) x))), p.add] at lower
  have upper := budget p (fun k z => ∑ b, f k b z) (Fintype.card (Fin g) * miss l)
    (fun k => budget p (f k) _ (e k))
  have h := add_le_add upper (budget p (fun j z => r.load j z.1 z.2) _ hm)
  apply (lower.trans h).trans_eq
  rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold miss ratio
  ring

#print axioms integral
#print axioms budget
#print axioms rows
#print axioms aggregate
end
end Stage50.Shared.Grid
