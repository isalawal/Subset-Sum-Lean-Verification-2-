import ConcretePrefix51

/-! Shared definition extracted unchanged from RowTransport51 so that
the isolated-witness recovery proof can be replayed independently of
the full bank and label transport. No new probability assumptions. -/
namespace Stage51.Probability.RowTransport
def phaseValues {P n : Nat} (v : Fin n → Fin P) : List Nat :=
  List.ofFn (fun i => (v i).val)
end Stage51.Probability.RowTransport
