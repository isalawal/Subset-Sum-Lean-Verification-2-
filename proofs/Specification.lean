import Parameters

/- Standalone real-valued specification. No box, alias error, trace object
   or computed endpoint occurs in the definition of either moment. -/
namespace Stage47.Spec
noncomputable section

def average (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  if P = 0 then (1/(2*Real.pi)) * intervalIntegral f 0 (2*Real.pi) MeasureTheory.volume
  else (∑ i ∈ Finset.range P, f (2*Real.pi*i/P)) / P

def series (a : List ℤ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 16,
    (((a[j]?.getD 0 : ℤ) : ℝ) / 100000000 * Real.cos (((j:ℝ)+1)*t) +
     ((a[j+16]?.getD 0 : ℤ) : ℝ) / 100000000 * Real.sin (((j:ℝ)+1)*t))

def powTwo (t : ℝ) := Real.exp (Real.log 2 * t)
def bits (t : ℝ) := Real.log t / Real.log 2
def moment (P : ℕ) (second : Bool) :=
  let delta := eta - tau
  let a := delta / (2*tau-eta)
  let zr := average P (fun w => powTwo (tilt * series R w))
  let zs := average P (fun w => powTwo (tilt * series S w))
  let k := bits zr + bits zs
  bits (average P (fun x =>
    let v := fun w => series R (x+w) + series S w
    let c := average P (fun w => powTwo (v w))
    let h := average P (fun w => powTwo (v w) * v w)
    let u := (tilt-1)*(h/c) + bits c - k
    let omega := (2-tilt)*(h/c) - 2*bits c + k
    (2 + 2*Real.cos x) *
      powTwo (if second then slopeTwo*(a*omega-u) else slopeOne*(delta-u))))

theorem series_eq (a : List ℤ) : series a = trigR a := by
  unfold series trigR entry coeffDen
  push_cast
  rfl

theorem moment_eq (P : ℕ) (b : Bool) : moment P b = actual P b := by
  unfold moment
  simp only [series_eq]
  rfl
#print axioms series_eq
#print axioms moment_eq
end
end Stage47.Spec
